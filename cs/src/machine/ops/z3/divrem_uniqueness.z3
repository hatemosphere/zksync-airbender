; 8-bit proxy soundness proof for the SIGNED DIV/REM constraint set in
; cs/src/machine/ops/mul_div.rs (DivRemOp, SUPPORT_SIGNED = true).
;
; Question answered: given the constraints the circuit actually enforces --
;   (1) mul relation: divisor_ext * quotient_ext + remainder_ext ==
;       dividend sign-extended, mod 2^2N (byte schoolbook w/ sign bytes)
;   (2) quotient_sign == (dividend_sign XOR divisor_sign) AND quotient != 0
;   (3) remainder_sign == dividend_sign AND remainder != 0
;   (4) |remainder| < |divisor| when divisor != 0
;       (the case-table encoding of (4) was proven equivalent to this in
;        ML's div_optim_signextension.z3)
;   (5) divisor == 0 forces quotient == -1 (all ones); remainder is then
;       pinned by (1): 0*q + r == dividend
; -- can ANY (quotient, remainder) other than the RISC-V-specified values
; satisfy them? Expect: unsat (the constraints pin q and r uniquely).
(set-logic QF_BV)

(declare-const n (_ BitVec 8)) ; dividend
(declare-const d (_ BitVec 8)) ; divisor
(declare-const q (_ BitVec 8)) ; quotient  (free: adversarial prover)
(declare-const r (_ BitVec 8)) ; remainder (free: adversarial prover)

(define-fun msb ((x (_ BitVec 8))) Bool (= ((_ extract 7 7) x) #b1))

; derived sign flags exactly as the circuit computes them
(define-fun n_sign () Bool (msb n))
(define-fun d_sign () Bool (msb d))
(define-fun q_sign () Bool (and (xor n_sign d_sign) (distinct q #x00)))
(define-fun r_sign () Bool (and n_sign (distinct r #x00)))

; circuit-style sign extension to double width
(define-fun ext ((x (_ BitVec 8)) (s Bool)) (_ BitVec 16)
  (concat (ite s #xFF #x00) x))

; (1) the mul relation, dividend embedded with its own sign extension
(define-fun relation_holds () Bool
  (= (bvadd (bvmul (ext d d_sign) (ext q q_sign)) (ext r r_sign))
     (ext n n_sign)))

; (4) modulus inequality on the sign-interpreted values
(define-fun abs16 ((x (_ BitVec 8)) (s Bool)) (_ BitVec 16)
  (ite s (bvneg (ext x s)) (ext x s)))
(define-fun modulus_ok () Bool
  (bvult (abs16 r r_sign) (abs16 d d_sign)))

; (5) div-by-zero: quotient pinned to all-ones
(define-fun div0_ok () Bool
  (=> (= d #x00) (= q #xFF)))

; RISC-V spec (bvsdiv/bvsrem truncate toward zero; INT_MIN/-1 wraps to
; INT_MIN which matches the spec result; x/0 handled separately)
(define-fun spec_q () (_ BitVec 8)
  (ite (= d #x00) #xFF (bvsdiv n d)))
(define-fun spec_r () (_ BitVec 8)
  (ite (= d #x00) n (bvsrem n d)))

(assert relation_holds)
(assert (=> (distinct d #x00) modulus_ok))
(assert div0_ok)

; adversarial goal: satisfy all constraints with a wrong result
(assert (or (distinct q spec_q) (distinct r spec_r)))
(check-sat)
