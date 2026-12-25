import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzk

/-!
# The divisibility hypothesis of `Honest` is constraint satisfaction

`Honest.dvd` asks that `Den` divide the constraint numerator of the *blinded* columns for every
blinding. With `Den = X ^ N - 1` (the Rust prover's denominator) and `g ^ N = 1`, blinding does
not change the numerator modulo `Den`: `f = t + (X ^ N - 1) b` and
`f(g X) = t(g X) + ((g X) ^ N - 1) b(g X) = t(g X) + (X ^ N - 1) b(g X)`. So the hypothesis is
exactly that `X ^ N - 1` divides the numerator of the unblinded trace `t`, i.e. that the folded
constraint vanishes on the trace domain.

* `numPoly_cols_sub_dvd`: `X ^ N - 1` divides the difference of the numerators of the blinded
  and unblinded columns.
* `dvd_numPoly_cols_iff`: for every blinding `b`, `Den` divides the numerator of the blinded
  columns iff it divides that of `t`.
-/

namespace Cryptix.CertiFRI.Zk.Hiding

open Cryptix.CertiFRI.Zk Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : ℕ}

theorem numPoly_cols_sub_dvd (C : Circuit F K d) (t : Fin C.w → F[X])
    (b : Fin C.w → Fin C.N → F) (hg : C.g ^ C.N = 1) :
    ((X : F[X]) ^ C.N - 1).map (algebraMap F K) ∣
      numPoly C.g C.Num (cols C t b) - numPoly C.g C.Num t := by
  unfold numPoly
  refine dvd_eval_sub_eval C.Num fun s => ?_
  have hZ : ((X : F[X]) ^ C.N - 1).map (algebraMap F K) = (X : K[X]) ^ C.N - 1 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hdiff : ∀ i, (cols C t b i).map (algebraMap F K) - (t i).map (algebraMap F K) =
      ((X : F[X]) ^ C.N - 1).map (algebraMap F K) *
        (polyOfFin (b i)).map (algebraMap F K) := by
    intro i
    simp only [cols, blindBase, Polynomial.map_add, Polynomial.map_mul]
    ring
  cases s with
  | inl i =>
    simp only [Sum.elim_inl]
    rw [hdiff i]
    exact dvd_mul_right _ _
  | inr i =>
    simp only [Sum.elim_inr]
    rw [← sub_comp, hdiff i, mul_comp, hZ]
    have hcomp : ((X : K[X]) ^ C.N - 1).comp (Polynomial.C (algebraMap F K C.g) * X) =
        (X : K[X]) ^ C.N - 1 := by
      rw [sub_comp, X_pow_comp, one_comp, mul_pow, ← C_pow, ← map_pow, hg, map_one, C_1,
        one_mul]
    rw [hcomp]
    exact dvd_mul_right _ _

/-- With `Den = X ^ N - 1` and `g ^ N = 1`, the divisibility hypothesis of `Honest` for one
blinding is the same as for the unblinded trace. -/
theorem dvd_numPoly_cols_iff (C : Circuit F K d) (t : Fin C.w → F[X])
    (hDen : C.Den = X ^ C.N - 1) (hg : C.g ^ C.N = 1) (b : Fin C.w → Fin C.N → F) :
    C.Den.map (algebraMap F K) ∣ numPoly C.g C.Num (cols C t b) ↔
      C.Den.map (algebraMap F K) ∣ numPoly C.g C.Num t := by
  rw [hDen]
  have h := numPoly_cols_sub_dvd C t b hg
  constructor
  · intro h1
    have h2 := dvd_sub h1 h
    rwa [sub_sub_cancel] at h2
  · intro h2
    have h1 := dvd_add h h2
    rwa [sub_add_cancel] at h1

end Cryptix.CertiFRI.Zk.Hiding
