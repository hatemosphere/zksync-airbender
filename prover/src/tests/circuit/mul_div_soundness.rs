//! Soundness probes for the mul/div family circuits.
//!
//! The compliance tests in `mul_div.rs` show the circuit ACCEPTS honest
//! witnesses (completeness). These tests probe the opposite direction: a
//! trace row claiming a WRONG rd for the executed operation must make the
//! constraint system unsatisfiable. If any tampered case satisfies the
//! constraints, the circuit is under-constrained for that operation.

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

            // sanity: the honest witness must satisfy and commit `good`
            let case = NonMemTestCase {
                label,
                rs1,
                rs2,
                rd: good,
            };
            let circuit_fn = if SIGNED {
                mul_div_circuit_with_preprocessed_bytecode::<_, _, true>
            } else {
                mul_div_circuit_with_preprocessed_bytecode::<_, _, false>
            };
            let regs =
                run_non_mem_circuit_test(&decoder_data, mul_div_table_addition_fn, circuit_fn, &case);
            assert_eq!(
                regs[rd_reg as usize], good,
                "{label}: honest case rs1={rs1:#010X} rs2={rs2:#010X} committed {:#010X}, spec says {good:#010X}",
                regs[rd_reg as usize]
            );

            // soundness: every tampered rd must be rejected
            for bad in mutations(good) {
                let case = NonMemTestCase {
                    label,
                    rs1,
                    rs2,
                    rd: bad,
                };
                run_non_mem_circuit_test_expect_unsat(
                    &decoder_data,
                    mul_div_table_addition_fn,
                    circuit_fn,
                    &case,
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
