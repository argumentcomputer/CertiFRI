import Cryptix.CertiAkita.ColumnBatch
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# A one-scalar column challenge for CertiAkita

Restrict the column coordinates of the existing low-bit-first MLE to
`[r, r², r⁴, ...]`. The resulting univariate polynomial determines every
column. At the last interpolation, its low coefficients specify the left
half of the table and its high coefficients specify the difference between
the two halves. Only the final root count needs a prime modulus.

This is a deterministic count for a fixed table, row point and target
vector. It does not bind these inputs to an adversary's oracle query.
-/

namespace Cryptix.CertiAkita.ColumnBatch

variable {q : ℕ} [NeZero q]

/-- Low bit first, with the final bit selecting the upper half of the table. -/
def curve : ℕ → Fin q → List (Fin q)
  | 0, _ => []
  | n+1, r => curve n r ++ [r^(2^n : ℕ)]

@[simp] theorem curve_length (n : ℕ) (r : Fin q) : (curve n r).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [curve, ih]

private def upper (n : ℕ) (f : ℕ → Fin q) (i : ℕ) := f (2^n + i)

private theorem mle_snoc (n : ℕ) (f : ℕ → Fin q) (r : Fin q) :
    mle (curve (n+1) r) f =
      lerp (r^(2^n : ℕ)) (mle (curve n r) f) (mle (curve n r) (upper n f)) := by
  rw [curve, Packing.mle_append]
  simp [mle, bindBit, Packing.collapse_at]
  rfl

open Polynomial
open scoped Fin.CommRing

noncomputable section

private def interpolate : ℕ → (ℕ → Fin q) → Polynomial (Fin q)
  | 0, f => C (f 0)
  | n+1, f =>
    let lo := interpolate n f
    let hi := interpolate n (upper n f)
    lo + (hi - lo) * X^(2^n : ℕ)

private theorem interpolate_eval (n : ℕ) (f : ℕ → Fin q) (r : Fin q) :
    (interpolate n f).eval r = mle (curve n r) f := by
  induction n generalizing f with
  | zero => simp [interpolate, curve, mle]
  | succ n ih =>
    rw [interpolate, mle_snoc]
    simp only [eval_add, eval_mul, eval_sub, eval_X_pow, ih, lerp]
    ring

private theorem interpolate_degree (n : ℕ) (f : ℕ → Fin q) :
    (interpolate n f).natDegree < 2^n := by
  induction n generalizing f with
  | zero => simp [interpolate]
  | succ n ih =>
    rw [interpolate, Nat.pow_succ]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have := ih f
      omega
    · refine natDegree_mul_le.trans_lt ?_
      have h₁ := (natDegree_sub_le _ _).trans_lt (max_lt (ih (upper n f)) (ih f))
      have h₂ := natDegree_X_pow_le (R := Fin q) (2^n)
      omega

private theorem split_coefficients (m : ℕ) (a b c d : Polynomial (Fin q))
    (ha : a.natDegree < m) (hc : c.natDegree < m)
    (h : a + (b-a)*X^m = c + (d-c)*X^m) : a = c ∧ b = d := by
  have low : a = c := by
    ext i : 2
    by_cases hi : i < m
    · have e := congrArg (fun p : Polynomial (Fin q) => p.coeff i) h
      simpa only [coeff_add, coeff_mul_X_pow', ite_eq_right (not_le.mpr hi), add_zero] using e
    · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (le_of_not_gt hi)),
        coeff_eq_zero_of_natDegree_lt (hc.trans_le (le_of_not_gt hi))]
  subst c
  have high : b - a = d - a := by
    ext i : 2
    have e := congrArg (fun p : Polynomial (Fin q) => p.coeff (i+m)) (add_left_cancel h)
    simpa only [coeff_mul_X_pow] using e
  exact ⟨rfl, sub_left_inj.mp high⟩

private theorem interpolate_injective (n : ℕ) (f g : ℕ → Fin q)
    (h : interpolate n f = interpolate n g) (i : ℕ) (hi : i < 2^n) : f i = g i := by
  induction n generalizing f g i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rw [interpolate, interpolate] at h
    exact C_injective h
  | succ n ih =>
    rw [interpolate, interpolate] at h
    have ⟨low, high⟩ := split_coefficients _ _ _ _ _ (interpolate_degree n f)
      (interpolate_degree n g) h
    by_cases hs : i < 2^n
    · exact ih _ _ low i hs
    · rw [Nat.pow_succ] at hi
      have e := ih _ _ high (i - 2^n) (by omega)
      simpa only [upper, Nat.add_sub_of_le (le_of_not_gt hs)] using e

/-- A wrong column target agrees on at most `2^n - 1` values of the scalar.
This includes all padded columns. The point `z` can be arbitrary. -/
theorem curve_roots (hq : Nat.Prime q) (z : List (Fin q)) (n : ℕ) (table v : ℕ → Fin q)
    (j : ℕ) (hj : j < 2^n) (hne : targets z table j ≠ v j) :
    (Finset.univ.filter (fun r : Fin q =>
      mle (z ++ curve n r) table = expected (curve n r) v)).card ≤ 2^n - 1 := by
  let _ : IsDomain (Fin q) := by
    cases q with
    | zero => exact (Nat.not_prime_zero hq).elim
    | succ k =>
      let _ : Fact (Nat.Prime (k+1)) := ⟨hq⟩
      exact inferInstanceAs (IsDomain (ZMod (k+1)))
  by_contra! many
  apply hne
  refine interpolate_injective n _ _ (eq_of_natDegree_lt_card_of_eval_eq' _ _
    (Finset.univ.filter (fun r : Fin q =>
      mle (z ++ curve n r) table = expected (curve n r) v)) ?_ ?_) j hj
  · intro r hr
    rw [interpolate_eval, interpolate_eval]
    simpa only [packed, expected] using (Finset.mem_filter.mp hr).2
  · exact (max_lt (interpolate_degree n _) (interpolate_degree n _)).trans_le (by omega)

end
end Cryptix.CertiAkita.ColumnBatch
