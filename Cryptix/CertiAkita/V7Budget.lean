import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.P3.Goldilocks
import Cryptix.CertiFRI.P3.Digest

/-!
# Five integer checks for the layout-8 pinned round budget

These checks use list size ten and the degree-five Goldilocks
extension. The point check rejects excessive exponents before
constructing a degree range or a power of two. Its guard follows
from the coset term alone. For an empty circuit list the point
numerator is zero. Key decoding and batch coverage are separate.
-/

namespace Cryptix.CertiAkita.V7.Budget

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

def fits (x : Nat) := decide (4 * 2^261 * x ≤ 3 * Goldilocks.order^5)

variable (sys : System Goldilocks Digest64) (B : BatchBounds)

def pointOk : Bool :=
  if sys.circuits.size = 0 then true
  else if sys.maxLogDegree + sys.fri.logBlowup < 56 then
    fits (10 * Admissible.zetaBound sys + Admissible.cosetBound sys)
  else false

def check : Bool :=
  pointOk sys &&
  fits (10 * (Admissible.constraintBound sys 5 - 1)) &&
  fits (2 * Admissible.rowItemBound B) &&
  fits (2 * Admissible.rowItemBound B * Admissible.lenBound sys B) &&
  fits (45 * B.rows)

theorem exponent_limit (live : 0 < sys.circuits.size)
    (ok : 4 * 2^261 * (10 * Admissible.zetaBound sys + Admissible.cosetBound sys) ≤
      3 * Goldilocks.order^5) : sys.maxLogDegree + sys.fri.logBlowup < 56 := by
  apply Nat.lt_of_not_ge
  intro high
  have core : 8 * 2^56 ≤ Admissible.cosetBound sys := by
    rw [Admissible.cosetBound]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ live)
      (Nat.pow_le_pow_right (by decide) high)
  have large : 3 * Goldilocks.order^5 < 4 * 2^261 * (8 * 2^56) := by decide +kernel
  have first : 8 * 2^56 ≤ 10 * Admissible.zetaBound sys + Admissible.cosetBound sys :=
    Nat.le_trans core (Nat.le_add_left ..)
  have scale := Nat.mul_le_mul_left (4 * 2^261) first
  exact (Nat.not_le_of_gt large) (Nat.le_trans scale ok)

theorem point_iff : pointOk sys = true ↔
    4 * 2^261 * (10 * Admissible.zetaBound sys + Admissible.cosetBound sys) ≤
      3 * Goldilocks.order^5 := by
  rw [pointOk]
  split
  · next empty =>
    have none : sys.circuits = #[] := Array.eq_empty_of_size_eq_zero empty
    generalize 4 * 2^261 = factor
    simp [Admissible.zetaBound,Admissible.cosetBound,none]
  · next nonempty =>
    split
    · exact decide_eq_true_iff
    · next large =>
      exact iff_of_false (by decide)
        (fun ok => large (exponent_limit sys (Nat.pos_of_ne_zero nonempty) ok))

theorem check_spec : check sys B = true ↔
    4 * 2^261 * (10 * (Admissible.constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order^5 ∧
    4 * 2^261 * (10 * Admissible.zetaBound sys + Admissible.cosetBound sys) ≤
      3 * Goldilocks.order^5 ∧
    4 * 2^261 * (2 * Admissible.rowItemBound B) ≤ 3 * Goldilocks.order^5 ∧
    4 * 2^261 * (2 * Admissible.rowItemBound B * Admissible.lenBound sys B) ≤
      3 * Goldilocks.order^5 ∧
    4 * 2^261 * (45 * B.rows) ≤ 3 * Goldilocks.order^5 := by
  simp only [check,Bool.and_eq_true,point_iff,fits,decide_eq_true_eq,and_assoc]
  exact and_left_comm

end Cryptix.CertiAkita.V7.Budget
