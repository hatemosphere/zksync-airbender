; 8-bit proxy (like div_optim_signextension.z3) for the multiplication family
; of enforce_mul_relation in cs/src/devices/optimization_context.rs.
;
; The circuit extends each operand to double width with sign-selected 0xFF
; bytes (op_sign_t = 0xff * sign_flag) and constrains
;   concat(mul_high, mul_low) == op1_ext * op2_ext  (mod 2^2N)
; via byte-level schoolbook multiplication with range-checked carries.
;
; This script proves that extension scheme yields exactly the RISC-V
; MULH / MULHSU / MUL semantics. Expect: unsat.
(set-logic QF_BV)

(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))

; circuit-style extension: high byte = 0xFF iff sign flag set
(define-fun ext_signed ((x (_ BitVec 8))) (_ BitVec 16)
  (concat (ite (= ((_ extract 7 7) x) #b1) #xFF #x00) x))
(define-fun ext_unsigned ((x (_ BitVec 8))) (_ BitVec 16)
  (concat #x00 x))

; MULH: both operands signed
(define-fun circuit_mulh () (_ BitVec 8)
  ((_ extract 15 8) (bvmul (ext_signed a) (ext_signed b))))
(define-fun spec_mulh () (_ BitVec 8)
  ((_ extract 15 8) (bvmul ((_ sign_extend 8) a) ((_ sign_extend 8) b))))

; MULHSU: op1 signed, op2 unsigned
(define-fun circuit_mulhsu () (_ BitVec 8)
  ((_ extract 15 8) (bvmul (ext_signed a) (ext_unsigned b))))
(define-fun spec_mulhsu () (_ BitVec 8)
  ((_ extract 15 8) (bvmul ((_ sign_extend 8) a) ((_ zero_extend 8) b))))

; MULHU: both unsigned
(define-fun circuit_mulhu () (_ BitVec 8)
  ((_ extract 15 8) (bvmul (ext_unsigned a) (ext_unsigned b))))
(define-fun spec_mulhu () (_ BitVec 8)
  ((_ extract 15 8) (bvmul ((_ zero_extend 8) a) ((_ zero_extend 8) b))))

; MUL: low half is extension-independent
(define-fun circuit_mul_low () (_ BitVec 8)
  ((_ extract 7 0) (bvmul (ext_signed a) (ext_signed b))))
(define-fun spec_mul_low () (_ BitVec 8)
  (bvmul a b))

(assert (or
  (distinct circuit_mulh spec_mulh)
  (distinct circuit_mulhsu spec_mulhsu)
  (distinct circuit_mulhu spec_mulhu)
  (distinct circuit_mul_low spec_mul_low)))
(check-sat)
