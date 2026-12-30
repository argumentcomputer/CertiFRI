import Cryptix.CertiAkita.Sumcheck
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Agreement of compressed sum-check messages

For each executable verifier update, construct the polynomial obtained
after restoring the omitted coefficient. If two previous targets differ,
the endpoint identities force the polynomials to differ. Their degrees
then bound the number of challenges on which the next targets agree.
The statements compare arbitrary messages fixed before the next draw.
-/

namespace Cryptix.CertiAkita.Sumcheck

open Polynomial
open scoped Fin.CommRing

noncomputable section

variable {q : ℕ} [NeZero q]

private def step (c : Fin q) (p : Polynomial (Fin q)) := C c + X * p

private theorem step_degree (c : Fin q) {p : Polynomial (Fin q)} {n : ℕ}
    (h : p.natDegree ≤ n) : (step c p).natDegree ≤ n+1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
  rw [Nat.add_comm n 1]
  exact Nat.add_le_add natDegree_X_le h

private def rangePoly (a : RangeMsg q) (tau t : Fin q) :=
  step (t - tau * (a.linear + a.quadratic)) (step a.linear (C a.quadratic))

private theorem range_eval (a : RangeMsg q) (tau t r : Fin q) :
    (rangePoly a tau t).eval r = a.next tau r t := by
  simp only [rangePoly, step, RangeMsg.next, eval_add, eval_C, eval_mul, eval_X]

private theorem range_degree (a : RangeMsg q) (tau t : Fin q) :
    (rangePoly a tau t).natDegree ≤ 2 :=
  step_degree _ (step_degree _ (by simp))

private def fusedPoly (a : FusedMsg q) (t : Fin q) :=
  step a.constant (step (t - 2 * a.constant - a.quadratic - a.cubic)
    (step a.quadratic (C a.cubic)))

private theorem fused_eval (a : FusedMsg q) (t r : Fin q) :
    (fusedPoly a t).eval r = a.next r t := by
  simp only [fusedPoly, step, FusedMsg.next, eval_add, eval_C, eval_mul, eval_X]

private theorem fused_degree (a : FusedMsg q) (t : Fin q) :
    (fusedPoly a t).natDegree ≤ 3 :=
  step_degree _ (step_degree _ (step_degree _ (by simp)))

private theorem collisions (hq : Nat.Prime q) {d : ℕ} {a b : Polynomial (Fin q)}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hne : a.eval 0 = b.eval 0 → a.eval 1 = b.eval 1 → False) :
    (Finset.univ.filter (fun r : Fin q => a.eval r = b.eval r)).card ≤ d := by
  let _ : IsDomain (Fin q) := by
    cases q with
    | zero => exact (Nat.not_prime_zero hq).elim
    | succ k =>
      let _ : Fact (Nat.Prime (k+1)) := ⟨hq⟩
      exact inferInstanceAs (IsDomain (ZMod (k+1)))
  by_contra! many
  have he := eq_of_natDegree_lt_card_of_eval_eq' a b _
    (fun _ h => (Finset.mem_filter.mp h).2) ((max_le ha hb).trans_lt many)
  exact hne (congrArg (eval 0) he) (congrArg (eval 1) he)

/-- Restoring the omitted constant preserves the quadratic bound even
when the shared equality weight is zero or one. -/
theorem range_roots (hq : Nat.Prime q) (a b : RangeMsg q) (tau s t : Fin q) (hne : s ≠ t) :
    (Finset.univ.filter (fun r : Fin q => a.next tau r s = b.next tau r t)).card ≤ 2 := by
  simp_rw [← range_eval]
  refine collisions hq (range_degree a tau s) (range_degree b tau t) ?_
  simp only [range_eval]
  intro h₀ h₁
  exact hne ((a.endpoints tau s).symm.trans
    ((congrArg₂ (lerp tau) h₀ h₁).trans (b.endpoints tau t)))

/-- Restoring the omitted linear term preserves the cubic bound. -/
theorem fused_roots (hq : Nat.Prime q) (a b : FusedMsg q) (s t : Fin q) (hne : s ≠ t) :
    (Finset.univ.filter (fun r : Fin q => a.next r s = b.next r t)).card ≤ 3 := by
  simp_rw [← fused_eval]
  refine collisions hq (fused_degree a s) (fused_degree b t) ?_
  simp only [fused_eval]
  intro h₀ h₁
  exact hne ((a.endpoints s).symm.trans ((congrArg₂ (· + ·) h₀ h₁).trans (b.endpoints t)))

end
end Cryptix.CertiAkita.Sumcheck
