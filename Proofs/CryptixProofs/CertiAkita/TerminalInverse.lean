import Cryptix.CertiAkita.TerminalInverse
import Mathlib.FieldTheory.Finite.Basic

/-!
# Correctness of automatic terminal inversion

Norm multiplicativity makes the scalar norm of any unit nonzero. Fermat's
little theorem then justifies modular powering over the base field. The
quadratic ring itself need not be a field.
-/

namespace Cryptix.CertiAkita.TerminalExtract

variable {q : ℕ} [NeZero q]

theorem scalarNorm_mul (x y : R q) : scalarNorm (x*y) = scalarNorm x * scalarNorm y := by
  simp only [scalarNorm, R.mul_re, R.mul_im]
  grind only

private theorem norm_nonzero (hq : Nat.Prime q) (x : R q)
    (unit : ∃ inv : R q, inv * x = ⟨1,0⟩) : scalarNorm x ≠ 0 := by
  obtain ⟨inv, hu⟩ := unit
  have h : scalarNorm inv * scalarNorm x = 1 := by
    rw [← scalarNorm_mul, hu]
    simp [scalarNorm]
  intro zero
  rw [zero, Fin.mul_zero] at h
  have impossible : 1 % q = 0 := congrArg Fin.val h.symm
  rw [Nat.mod_eq_of_lt hq.one_lt] at impossible
  contradiction

private theorem fermat (hq : Nat.Prime q) (x : Fin q) (hx : x ≠ 0) : x ^ (q-1) = 1 := by
  cases q with
  | zero => exact (Nat.not_prime_zero hq).elim
  | succ k =>
    let _ : Fact (Nat.Prime (k+1)) := ⟨hq⟩
    exact ZMod.pow_card_sub_one_eq_one (p := k+1) (a := x) hx

theorem inverse_mul (hq : Nat.Prime q) (x : R q) (unit : ∃ inv : R q, inv * x = ⟨1,0⟩) :
    inverse x * x = ⟨1,0⟩ := by
  have cancel : scalarNorm x ^ (q-2) * scalarNorm x = 1 := by
    have := hq.one_lt
    rw [← Fin.pow_succ, show q-2+1 = q-1 by omega]
    exact fermat hq _ (norm_nonzero hq x unit)
  have scale (c : Fin q) :
      R.scale c ⟨x.re, -x.im⟩ * x = ⟨c * scalarNorm x, 0⟩ := by
    apply R.ext <;> simp only [R.scale, R.mul_re, R.mul_im, scalarNorm] <;> grind only
  rw [inverse, scale, cancel]

theorem half_add (hq : Nat.Prime q) (odd : 2 < q) :
    Fin.ofNat q ((q+1)/2) + Fin.ofNat q ((q+1)/2) = 1 := by
  have parity := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  apply Fin.ext
  change (((q+1)/2) % q + ((q+1)/2) % q) % q = 1 % q
  rw [← Nat.add_mod, show (q+1)/2 + (q+1)/2 = q+1 by omega, Nat.add_mod_left]

/-- Every successful output satisfies all weak opening conditions for
any positive modulus, even without a primality or unit hypothesis. -/
theorem autoSolve_sound (st : Statement q) {o : Opening st}
    (h : autoSolve? st = some o) : WeakOpening st o :=
  solve_sound st _ _ h

/-- If an opening exists on the unit branch, no auxiliary hint is needed. -/
theorem autoSolve_complete (st : Statement q) (hq : Nat.Prime q) (odd : 2 < q)
    (unit : ∃ inv : R q, inv * determinant st = ⟨1,0⟩)
    (h : ∃ o, WeakOpening st o) : (autoSolve? st).isSome = true :=
  solve_complete st _ _ (half_add hq odd) (inverse_mul hq _ unit) h

end Cryptix.CertiAkita.TerminalExtract
