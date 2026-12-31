import Cryptix.CertiAkita.Fold
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Root count for a single packing-fold verifier row

The setup, column values, point and root challenge are fixed before the
ring evaluation scalar is drawn. The ordinary scan has degree at most
two. The quotient correction can have degree three because the decoded
quotient of an arbitrary table can have a nonzero high coefficient.
-/

namespace Cryptix.CertiAkita.Params

open Polynomial
open scoped Fin.CommRing

noncomputable section

variable {q : ℕ} [NeZero q]

private def Cubic (f : Fin q → Fin q) : Prop :=
  ∃ P : Polynomial (Fin q), P.natDegree ≤ 3 ∧ ∀ u, P.eval u = f u

private def affine (x : R q) : Polynomial (Fin q) := C x.re + X * C x.im

private theorem affine_eval (x : R q) (u : Fin q) :
    (affine x).eval u = R.eval u x := by
  simp only [affine, eval_add, eval_C, eval_mul, eval_X, R.eval]

private theorem affine_degree (x : R q) : (affine x).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
  simpa using natDegree_X_le (R := Fin q)

private def divisor (q : ℕ) [NeZero q] : Polynomial (Fin q) := X * X + 1

private theorem divisor_degree : (divisor q).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
  exact Nat.add_le_add natDegree_X_le natDegree_X_le

private theorem cubic_const (x : Fin q) : Cubic (fun _ => x) :=
  ⟨C x, by simp, fun _ => eval_C⟩

private theorem cubic_eval (x : R q) : Cubic (fun u => R.eval u x) :=
  ⟨affine x, (affine_degree x).trans (by decide), affine_eval x⟩

private theorem cubic_scan (n : ℕ) (a x : ℕ → R q) :
    Cubic (fun u => R.scan u n a x) := by
  refine ⟨affine (R.dot n a x) + divisor q * C (R.carry n a x), ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ((affine_degree _).trans (by decide))
      (natDegree_mul_le.trans ?_))
    rw [natDegree_C, Nat.add_zero]
    exact divisor_degree.trans (by decide)
  · intro u
    simp only [R.scan_eq, divisor, eval_add, affine_eval, eval_mul, eval_X, eval_one, eval_C]

private theorem cubic_correction (x : R q) :
    Cubic (fun u => (u*u+1) * R.eval u x) := by
  refine ⟨divisor q * affine x, natDegree_mul_le.trans
    (Nat.add_le_add divisor_degree (affine_degree x)), ?_⟩
  intro u
  simp only [divisor, eval_add, eval_mul, eval_X, eval_one, affine_eval]

private theorem cubic_sub {f g : Fin q → Fin q} (hf : Cubic f) (hg : Cubic g) :
    Cubic (fun u => f u - g u) := by
  obtain ⟨P, hp, ep⟩ := hf
  obtain ⟨Q, hq, eq⟩ := hg
  exact ⟨P-Q, (natDegree_sub_le _ _).trans (max_le hp hq),
    fun u => by rw [eval_sub, ep, eq]⟩

private theorem cubic_lhs (p : Params q) (r : Point q) (c : ℕ → R q)
    (w : ℕ → Fin q) (i : ℕ) (hi : i < 9) :
    Cubic (fun u => p.lhs r c u w i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lhs]
  · exact cubic_sub (cubic_scan _ _ _) (cubic_eval _)
  · exact cubic_sub (cubic_scan _ _ _) (cubic_scan _ _ _)
  · exact cubic_sub (cubic_scan _ _ _) (cubic_eval _)
  · exact cubic_sub (cubic_scan _ _ _) (cubic_eval _)
  · exact cubic_sub (cubic_scan _ _ _) (cubic_eval _)
  · exact cubic_sub (cubic_scan _ _ _) (cubic_eval _)
  · exact cubic_scan _ _ _
  · exact cubic_scan _ _ _
  · exact cubic_const _

private theorem cubic_row (p : Params q) (r : Point q) (c : ℕ → R q)
    (w : ℕ → Fin q) (i : ℕ) (hi : i < 9) :
    Cubic (fun u => p.row r c u i w) := by
  by_cases h : i < 8
  · simp only [row, h, ↓reduceIte]
    exact cubic_sub (cubic_lhs p r c w i hi) (cubic_correction _)
  · simp only [row, h, ↓reduceIte]
    exact cubic_lhs p r c w i hi

private theorem cubic_target (cm op : R q) (v : Fin q) (i : ℕ) :
    Cubic (fun u => target cm op v u i) := by
  by_cases h₆ : i = 6
  · subst i
    exact cubic_eval cm
  by_cases h₇ : i = 7
  · subst i
    exact cubic_eval op
  by_cases h₈ : i = 8
  · subst i
    exact cubic_const v
  have zero (u : Fin q) : target cm op v u i = 0 := by
    unfold target
    split <;> first | rfl | omega
  simp only [zero]
  exact cubic_const _

/-- Any scalar witnessing failure of a row suffices to bound the number
of scalars at which the same row could pass. -/
theorem row_roots (hq : Nat.Prime q) (p : Params q) (cm op : R q) (r : Point q) (v : Fin q)
    (c : ℕ → R q) (w : ℕ → Fin q) (i : ℕ) (hi : i < 9) (a : Fin q)
    (diff : p.row r c a i w ≠ target cm op v a i) :
    (Finset.univ.filter (fun u : Fin q => p.row r c u i w = target cm op v u i)).card ≤ 3 := by
  let _ : IsDomain (Fin q) := by
    cases q with
    | zero => exact (Nat.not_prime_zero hq).elim
    | succ k =>
      let _ : Fact (Nat.Prime (k+1)) := ⟨hq⟩
      exact inferInstanceAs (IsDomain (ZMod (k+1)))
  obtain ⟨P, hp, ep⟩ := cubic_row p r c w i hi
  obtain ⟨Q, ht, et⟩ := cubic_target cm op v i
  by_contra! many
  have he := eq_of_natDegree_lt_card_of_eval_eq' P Q _
    (fun u h => by rw [ep, et]; exact (Finset.mem_filter.mp h).2)
    ((max_le hp ht).trans_lt many)
  exact diff ((ep a).symm.trans ((congrArg (eval a) he).trans (et a)))

end
end Cryptix.CertiAkita.Params
