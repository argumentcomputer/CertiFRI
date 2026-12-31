import Cryptix.CertiAkita.DisclosureBudget
import Cryptix.CertiAkita.AirWork

/-!
# Cost of two security estimates at a common query ceiling

The M22 WHIR estimate contributes 62/64 of its own squared query
curve. The two experiments can have different counts. The caller must
include any additional losses in the supplied allowance. This check
performs integer arithmetic and does not certify a composed verifier.
-/

namespace Cryptix.CertiAkita.OuterAir.AirBudget

variable {n base : Nat} (p : AirBudget n base)

def whir (inner : Nat) := 62 * inner^2 * 2^250
def ceiling (N : Nat) := N^2 * 2^256

def checkPair (Q inner N allowance : Nat) : Bool :=
  decide (n ≤ 252) && decide (p.count Q ≤ N) && decide (inner ≤ N) &&
    decide (N ≤ 2^64) &&
    decide (p.information Q + whir inner + allowance ≤ ceiling N)

theorem checkPair_iff (Q inner N allowance : Nat) :
    p.checkPair Q inner N allowance = true ↔
      n ≤ 252 ∧ p.count Q ≤ N ∧ inner ≤ N ∧ N ≤ 2^64 ∧
      p.information Q + whir inner + allowance ≤ ceiling N := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- At a common count of 2⁶⁴ the strengthened profile reserves at
least 2⁻¹³⁵ for additional terms. The previous estimate already
overruns the target before any allowance is added. -/
theorem boundary :
    disclosed.checkPair publicLimit (2^64) (2^64) 0 = false ∧
    strengthened.checkPair publicLimit (2^64) (2^64) (2^377) = true ∧
    strengthened.checkPair publicLimit (2^64) (2^64) (3*2^376 - 166) = true ∧
    strengthened.checkPair publicLimit (2^64) (2^64) (3*2^376 - 165) = false := by
  decide +kernel

end Cryptix.CertiAkita.OuterAir.AirBudget
