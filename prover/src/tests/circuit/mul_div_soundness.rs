//! Soundness probes for the mul/div family circuits.
//!
//! The compliance tests in `mul_div.rs` show the circuit ACCEPTS honest
//! witnesses (completeness). These tests probe the opposite direction: after
//! honest witness generation, the variables carrying the rd write value are
//! overridden with a wrong value and the algebraic constraints are
//! re-evaluated — they must be violated. If any tampered assignment still
//! satisfies every constraint, nothing in the constraint system pins the
//! committed rd to the executed operation, i.e. the circuit is
//! under-constrained for that op.
//!
//! Scope caveat: only algebraic constraints are re-evaluated (the same set
//! `is_satisfied` checks). Lookup/range arguments are not, so these probes
//! specifically target the "rd is bound by constraints" property, with the
//! rest of the witness left honest.

use super::encoding::encode_r;
use super::*;

use cs::machine::ops::unrolled::decoder::DivMulDecoder;
use cs::machine::ops::unrolled::mul_div::*;

const FAMILY_IDX: u8 = common_constants::circuit_families::MUL_DIV_CIRCUIT_FAMILY_IDX;

const MUL_FUNCT3: u32 = 0b000;
const MULH_FUNCT3: u32 = 0b001;
const MULHSU_FUNCT3: u32 = 0b010;
const MULHU_FUNCT3: u32 = 0b011;
const DIV_FUNCT3: u32 = 0b100;
const DIVU_FUNCT3: u32 = 0b101;
const REM_FUNCT3: u32 = 0b110;
const REMU_FUNCT3: u32 = 0b111;

/// RISC-V M-extension reference semantics.
fn spec(funct3: u32, rs1: u32, rs2: u32) -> u32 {
    let s1 = rs1 as i32;
    let s2 = rs2 as i32;
    match funct3 {
        MUL_FUNCT3 => rs1.wrapping_mul(rs2),
        MULH_FUNCT3 => (((s1 as i64).wrapping_mul(s2 as i64)) >> 32) as u32,
        MULHSU_FUNCT3 => (((s1 as i64).wrapping_mul(rs2 as u64 as i64)) >> 32) as u32,
        MULHU_FUNCT3 => (((rs1 as u64) * (rs2 as u64)) >> 32) as u32,
        DIV_FUNCT3 => {
            if rs2 == 0 {
                u32::MAX
            } else if s1 == i32::MIN && s2 == -1 {
                rs1
            } else {
                s1.wrapping_div(s2) as u32
            }
        }
        DIVU_FUNCT3 => {
            if rs2 == 0 {
                u32::MAX
            } else {
                rs1 / rs2
            }
        }
        REM_FUNCT3 => {
            if rs2 == 0 {
                rs1
            } else if s1 == i32::MIN && s2 == -1 {
                0
            } else {
                s1.wrapping_rem(s2) as u32
            }
        }
        REMU_FUNCT3 => {
            if rs2 == 0 {
                rs1
            } else {
                rs1 % rs2
            }
        }
        _ => unreachable!(),
    }
}

/// Operand values covering sign boundaries, zero divisors and the
/// INT_MIN / -1 overflow case.
const INPUTS: &[u32] = &[
    0x00000000, 0x00000001, 0x00000002, 0x00000003, 0x0000B505, 0x7FFFFFFF, 0x80000000,
    0x80000001, 0xFFFF4AFD, 0xFFFFFFFE, 0xFFFFFFFF,
];

fn mutations(rd: u32) -> impl Iterator<Item = u32> {
    [
        rd ^ 1,
        rd ^ 0x8000_0000,
        rd.wrapping_add(1),
        !rd,
        if rd == 0 { 0xDEAD_BEEF } else { 0 },
    ]
    .into_iter()
    .filter(move |&bad| bad != rd)
}

fn limbs(value: u32) -> (Mersenne31Field, Mersenne31Field) {
    (
        Mersenne31Field::new(value & 0xFFFF),
        Mersenne31Field::new(value >> 16),
    )
}

fn probe<const SIGNED: bool>(label: &'static str, funct3: u32) {
    // rd/rs1/rs2 register indices are arbitrary but distinct
    let (rd_reg, rs1_reg, rs2_reg) = (3u32, 1u32, 2u32);
    let encoding = encode_r(funct3, 0b0000001, rd_reg, rs1_reg, rs2_reg);
    let decoder_data = prepare_decoder_data(
        encoding,
        Box::new(DivMulDecoder::<SIGNED>),
        FAMILY_IDX,
        &[],
    );

    for &rs1 in INPUTS {
        for &rs2 in INPUTS {
            let good = spec(funct3, rs1, rs2);
            let case = NonMemTestCase {
                label,
                rs1,
                rs2,
                rd: good,
            };
            let trace_data = make_trace_data_with_pc(&case, 0, 4);

            let oracle = NonMemoryCircuitOracle {
                inner: &trace_data,
                decoder_table: &decoder_data,
                default_pc_value_in_padding: 4,
            };
            let oracle: NonMemoryCircuitOracle<'static> = unsafe { core::mem::transmute(oracle) };
            let mut cs =
                BasicAssembly::<Mersenne31Field>::new_with_oracle_and_preprocessed_decoder(
                    oracle,
                    decoder_data.to_vec(),
                );
            mul_div_table_addition_fn(&mut cs);
            if SIGNED {
                mul_div_circuit_with_preprocessed_bytecode::<_, _, true>(&mut cs);
            } else {
                mul_div_circuit_with_preprocessed_bytecode::<_, _, false>(&mut cs);
            }

            assert!(
                cs.is_satisfied(),
                "{label}: honest case rs1={rs1:#010X} rs2={rs2:#010X} rd={good:#010X} did not satisfy"
            );

            // locate the rd write query and its write-value variables
            let (write_vars, committed) = {
                let query = cs
                    .shuffle_ram_queries
                    .iter()
                    .filter(|q| {
                        !q.is_readonly()
                            && q.query_type.get_register_id(&cs).map(|id| id as u32)
                                == Some(rd_reg)
                    })
                    .last()
                    .expect("rd write query must exist");
                (query.write_value, query.get_write_value(&cs))
            };
            assert_eq!(
                committed, good,
                "{label}: rs1={rs1:#010X} rs2={rs2:#010X} circuit committed {committed:#010X}, spec says {good:#010X}"
            );

            // control: overriding with the honest value must keep constraints satisfied
            let (lo, hi) = limbs(good);
            assert!(
                cs.constraints_hold_with_overrides(&[(write_vars[0], lo), (write_vars[1], hi)]),
                "{label}: control override with honest rd broke constraints — probe harness bug"
            );

            // soundness: every tampered rd write must violate some constraint
            for bad in mutations(good) {
                let (lo, hi) = limbs(bad);
                assert!(
                    !cs.constraints_hold_with_overrides(&[
                        (write_vars[0], lo),
                        (write_vars[1], hi)
                    ]),
                    "{label}: rs1={rs1:#010X} rs2={rs2:#010X} tampered rd={bad:#010X} still satisfies all constraints (spec rd={good:#010X})"
                );
            }
        }
    }
}

#[test]
fn test_mul_soundness() {
    probe::<true>("MUL", MUL_FUNCT3);
}

#[test]
fn test_mulh_soundness() {
    probe::<true>("MULH", MULH_FUNCT3);
}

#[test]
fn test_mulhsu_soundness() {
    probe::<true>("MULHSU", MULHSU_FUNCT3);
}

#[test]
fn test_mulhu_soundness() {
    probe::<true>("MULHU", MULHU_FUNCT3);
}

#[test]
fn test_div_soundness() {
    probe::<true>("DIV", DIV_FUNCT3);
}

#[test]
fn test_divu_soundness() {
    probe::<true>("DIVU", DIVU_FUNCT3);
}

#[test]
fn test_rem_soundness() {
    probe::<true>("REM", REM_FUNCT3);
}

#[test]
fn test_remu_soundness() {
    probe::<true>("REMU", REMU_FUNCT3);
}

// Unsigned-only circuit variant (the config zksync-os production uses)

#[test]
fn test_mul_unsigned_circuit_soundness() {
    probe::<false>("MUL(unsigned circuit)", MUL_FUNCT3);
}

#[test]
fn test_mulhu_unsigned_circuit_soundness() {
    probe::<false>("MULHU(unsigned circuit)", MULHU_FUNCT3);
}

#[test]
fn test_divu_unsigned_circuit_soundness() {
    probe::<false>("DIVU(unsigned circuit)", DIVU_FUNCT3);
}

#[test]
fn test_remu_unsigned_circuit_soundness() {
    probe::<false>("REMU(unsigned circuit)", REMU_FUNCT3);
}
