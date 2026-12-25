import CryptixProofs.CertiFRI.Theory.Zk.ResidueSim

/-!
# Coordinate polynomials

A polynomial `P` with coefficients in an extension `K` of `F` is committed by the hiding prover
as its coordinate polynomials along a basis `e` of `K` over `F` (one base-field column per
coordinate). `coordPoly e j P` is the `j`-th of them.

* `coeff_coordPoly`, `sum_coordPoly`: `P = ∑ j, e j * coordPoly e j P`.
* `eval_coordPoly`: at a base-field point `x`, the coordinate polynomial takes the coordinate of
  `P(x)`.
* `aeval_coordPoly_eq_of_dvd`: two `K`-polynomials congruent modulo the minimal polynomial of `ζ`
  (after multiplication by a denominator `Den` with `Den(ζ) ≠ 0`) have coordinate polynomials
  with equal values at `ζ`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators

section CoordPoly

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]

/-- The `j`-th coordinate polynomial of `P` along the basis `e`. -/
noncomputable def coordPoly (e : Basis ι F K) (j : ι) (P : K[X]) : F[X] :=
  ∑ n ∈ P.support, monomial n (e.repr (P.coeff n) j)

omit [Fintype ι] in
theorem coeff_coordPoly (e : Basis ι F K) (j : ι) (P : K[X]) (n : ℕ) :
    (coordPoly e j P).coeff n = e.repr (P.coeff n) j := by
  rw [coordPoly, finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      simp [coeff_monomial, hk]
    · intro h
      exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hn]
      simp
    · intro k hk
      have : k ≠ n := fun h => hn (h ▸ hk)
      simp [coeff_monomial, this]

/-- A polynomial is the recombination of its coordinate polynomials. -/
theorem sum_coordPoly (e : Basis ι F K) (P : K[X]) :
    ∑ j, C (e j) * (coordPoly e j P).map (algebraMap F K) = P := by
  ext n
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_map, coeff_coordPoly]
  conv_rhs => rw [← e.sum_repr (P.coeff n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]

/-- At a base-field point the coordinate polynomial takes the coordinate of the value. -/
theorem eval_coordPoly (e : Basis ι F K) (j : ι) (P : K[X]) (x : F) :
    (coordPoly e j P).eval x = e.repr (P.eval (algebraMap F K x)) j := by
  conv_rhs => rw [← sum_coordPoly e P]
  rw [eval_finsetSum]
  have : ∀ i, (C (e i) * (coordPoly e i P).map (algebraMap F K)).eval (algebraMap F K x) =
      (coordPoly e i P).eval x • e i := by
    intro i
    rw [eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, Algebra.smul_def,
      mul_comm]
    rfl
  simp_rw [this]
  rw [e.repr_sum_self]

omit [Fintype ι] in
/-- `coordPoly` commutes with subtraction. -/
theorem coordPoly_sub (e : Basis ι F K) (j : ι) (P P' : K[X]) :
    coordPoly e j (P - P') = coordPoly e j P - coordPoly e j P' := by
  ext n
  simp [coeff_coordPoly]

/-- Coordinate polynomials of `K`-polynomials whose products with `Den` agree modulo the
minimal polynomial of `ζ` take equal values at `ζ`, when `Den(ζ) ≠ 0`. -/
theorem aeval_coordPoly_eq_of_dvd [FiniteDimensional F K] (e : Basis ι F K) {ζ : K}
    {P P' : K[X]} {Den : F[X]} (hDen : aeval ζ Den ≠ 0)
    (h : (minpoly F ζ).map (algebraMap F K) ∣ (P - P') * Den.map (algebraMap F K)) (j : ι) :
    aeval ζ (coordPoly e j P) = aeval ζ (coordPoly e j P') := by
  refine aeval_coords_eq e (fun j => coordPoly e j P) (fun j => coordPoly e j P') hDen ?_ j
  have hsum : ∑ i, C (e i) * (coordPoly e i P - coordPoly e i P').map (algebraMap F K) =
      P - P' := by
    rw [← sum_coordPoly e (P - P')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordPoly_sub]
  rw [hsum]
  exact h

end CoordPoly

end Cryptix.CertiFRI.Zk
