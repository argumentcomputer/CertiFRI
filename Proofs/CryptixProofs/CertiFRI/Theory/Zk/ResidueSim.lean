import CryptixProofs.CertiFRI.Theory.Zk.BaseFieldEval

/-!
# What the openings of base-field columns determine

A simulator of the hiding STARK knows the values of each committed base-field column `f` at the
out-of-domain point `ζ ∈ K`, at its successor `g * ζ`, and at the query points, but not `f`.
These lemmas say which derived quantities are functions of those values alone, so that a
simulator may compute them from *any* base polynomial `f̃` with the same opened values.

* `deepQuot f z = (f - f(z)) / (X - z)`, the DEEP quotient of a base column at `z ∈ K`.
* `dvd_deepQuot_sub_self`, `dvd_deepQuot_sub_of_coprime`: if `M ∣ f - f̃` in `F[X]` and
  `M = (X - ζ) * M'` in `K[X]`, the DEEP quotients of `f` and `f̃` at `ζ` (or at a point `z` with
  `X - z` coprime to `M'`, such as `g * ζ`) agree modulo `M'`.
* `dvd_coords`: if the minimal polynomial `m` of `ζ` divides `∑ i, e i * P i` in `K[X]`, with
  `e` a basis of `K` over `F` and `P i ∈ F[X]`, then `m ∣ P i` for every `i`. A `K`-polynomial
  committed as its coordinate columns therefore has coordinate values at `ζ` determined by its
  residue modulo `m`.
* `aeval_coords_eq`: two families of coordinate polynomials whose recombinations, multiplied by
  a denominator `Den ∈ F[X]` with `Den(ζ) ≠ 0`, agree modulo `m` have equal values at `ζ`.
* `dvd_eval_sub_eval`: a polynomial expression (an `MvPolynomial` with coefficients in `K[X]`)
  respects congruence modulo any polynomial.
* `minpoly_map_dvd_of_aeval_eq`, `minpoly_map_dvd_comp_of_aeval_eq`: equal values at `ζ` make
  `f - f̃` divisible by `m`; equal values at `g * ζ` make `(f - f̃)(g X)` divisible by `m`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators

section ResidueSim

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The DEEP quotient `(f - f(z)) / (X - z)` of a base-field polynomial at `z ∈ K`. -/
noncomputable def deepQuot (f : F[X]) (z : K) : K[X] :=
  (f.map (algebraMap F K) - C (aeval z f)) /ₘ (X - C z)

theorem X_sub_C_mul_deepQuot (f : F[X]) (z : K) :
    (X - C z) * deepQuot f z = f.map (algebraMap F K) - C (aeval z f) := by
  rw [deepQuot, mul_divByMonic_eq_iff_isRoot]
  simp [IsRoot, eval_map_algebraMap]

theorem X_sub_C_mul_deepQuot_sub {f f' : F[X]} {z : K} (h : aeval z f = aeval z f') :
    (X - C z) * (deepQuot f z - deepQuot f' z) = (f - f').map (algebraMap F K) := by
  rw [mul_sub, X_sub_C_mul_deepQuot, X_sub_C_mul_deepQuot, h, Polynomial.map_sub]
  ring

/-- DEEP quotients at `ζ` agree modulo `M'` when `M = (X - ζ) M'` divides the difference. -/
theorem dvd_deepQuot_sub_self {f f' M : F[X]} {ζ : K} {M' : K[X]}
    (hM : M.map (algebraMap F K) = (X - C ζ) * M') (hdvd : M ∣ f - f')
    (hval : aeval ζ f = aeval ζ f') :
    M' ∣ deepQuot f ζ - deepQuot f' ζ := by
  obtain ⟨A, hA⟩ := hdvd
  have h := X_sub_C_mul_deepQuot_sub hval
  rw [hA, Polynomial.map_mul, hM, mul_assoc] at h
  exact ⟨_, mul_left_cancel₀ (X_sub_C_ne_zero ζ) h⟩

/-- DEEP quotients at a point `z` with `X - z` coprime to `M'` agree modulo `M'`. -/
theorem dvd_deepQuot_sub_of_coprime {f f' M : F[X]} {ζ z : K} {M' : K[X]}
    (hM : M.map (algebraMap F K) = (X - C ζ) * M') (hdvd : M ∣ f - f')
    (hval : aeval z f = aeval z f') (hcop : IsCoprime M' (X - C z)) :
    M' ∣ deepQuot f z - deepQuot f' z := by
  obtain ⟨A, hA⟩ := hdvd
  have h := X_sub_C_mul_deepQuot_sub hval
  rw [hA, Polynomial.map_mul, hM] at h
  refine hcop.dvd_of_dvd_mul_left ⟨(X - C ζ) * A.map (algebraMap F K), ?_⟩
  rw [h]
  ring

/-- `X - z` is coprime to a polynomial that does not vanish at `z`. -/
theorem isCoprime_X_sub_C_of_eval_ne {P : K[X]} {z : K} (hz : P.eval z ≠ 0) :
    IsCoprime P (X - C z) := by
  refine ((irreducible_X_sub_C z).coprime_iff_not_dvd.mpr ?_).symm
  rw [dvd_iff_isRoot]
  exact hz

/-- If the minimal polynomial of `ζ` divides a recombination `∑ e i * P i` of base-field
polynomials along a basis `e`, it divides every `P i`. -/
theorem dvd_coords {ι : Type*} [Fintype ι] (e : Basis ι F K) {m : F[X]} (hm : m.Monic)
    (P : ι → F[X])
    (h : m.map (algebraMap F K) ∣ ∑ i, C (e i) * (P i).map (algebraMap F K)) :
    ∀ i, m ∣ P i := by
  classical
  set B : ι → F[X] := fun i => P i %ₘ m with hB
  set S : K[X] := ∑ i, C (e i) * (B i).map (algebraMap F K) with hS
  have hsplit : S = ∑ i, C (e i) * (P i).map (algebraMap F K) -
      m.map (algebraMap F K) * ∑ i, C (e i) * (P i /ₘ m).map (algebraMap F K) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := modByMonic_add_div (P i) m
    have hmap := congrArg (Polynomial.map (algebraMap F K)) this
    rw [Polynomial.map_add, Polynomial.map_mul] at hmap
    rw [hB]
    dsimp only
    rw [← hmap]
    ring
  have hSdvd : m.map (algebraMap F K) ∣ S := by
    rw [hsplit]
    exact dvd_sub h (dvd_mul_right _ _)
  have hmK : (m.map (algebraMap F K)).Monic := hm.map _
  have hdeg : S.degree < (m.map (algebraMap F K)).degree := by
    rw [degree_map]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hm.ne_zero))]
    intro i _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (le_refl _)) ?_
    rw [zero_add, degree_map]
    exact degree_modByMonic_lt _ hm
  have hS0 : S = 0 := eq_zero_of_dvd_of_degree_lt hSdvd hdeg
  have hcoeff : ∀ (l : ℕ) (i : ι), (B i).coeff l = 0 := by
    intro l
    have hl := congrArg (fun p : K[X] => p.coeff l) hS0
    simp only [hS, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at hl
    have hli := (Fintype.linearIndependent_iff.mp e.linearIndependent)
      (fun i => (B i).coeff l) (by
        rw [← hl]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, mul_comm])
    exact hli
  intro i
  rw [← modByMonic_eq_zero_iff_dvd hm]
  ext l
  rw [coeff_zero]
  exact hcoeff l i

/-- Coordinate polynomials whose recombinations times `Den` agree modulo the minimal polynomial
of `ζ` have equal values at `ζ`, when `Den(ζ) ≠ 0`. -/
theorem aeval_coords_eq [FiniteDimensional F K] {ι : Type*} [Fintype ι] (e : Basis ι F K)
    {ζ : K} (Q Q' : ι → F[X]) {Den : F[X]} (hDen : aeval ζ Den ≠ 0)
    (h : (minpoly F ζ).map (algebraMap F K) ∣
      (∑ i, C (e i) * (Q i - Q' i).map (algebraMap F K)) * Den.map (algebraMap F K)) :
    ∀ i, aeval ζ (Q i) = aeval ζ (Q' i) := by
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have hcop : IsCoprime (minpoly F ζ) Den := by
    refine (minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hd => hDen ?_
    obtain ⟨c, rfl⟩ := hd
    simp [minpoly.aeval]
  have hcopK := hcop.map (Polynomial.mapRingHom (algebraMap F K))
  have h2 := hcopK.dvd_of_dvd_mul_right h
  intro i
  have hdi := dvd_coords e (minpoly.monic hint) (fun i => Q i - Q' i) h2 i
  have := aeval_eq_zero_of_dvd_aeval_eq_zero hdi (minpoly.aeval F ζ)
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- A polynomial expression respects congruence modulo `P`. -/
theorem dvd_eval_sub_eval {σ R : Type*} [CommRing R] {P : R} (Num : MvPolynomial σ R)
    {v v' : σ → R} (h : ∀ s, P ∣ v s - v' s) :
    P ∣ MvPolynomial.eval v Num - MvPolynomial.eval v' Num := by
  induction Num using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p s hp =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have : MvPolynomial.eval v p * v s - MvPolynomial.eval v' p * v' s =
        (MvPolynomial.eval v p - MvPolynomial.eval v' p) * v s +
          MvPolynomial.eval v' p * (v s - v' s) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h s) _)

/-- Equal values at `ζ` make the difference divisible by the minimal polynomial of `ζ`. -/
theorem minpoly_map_dvd_of_aeval_eq [FiniteDimensional F K] {ζ : K} {f f' : F[X]}
    (h : aeval ζ f = aeval ζ f') :
    (minpoly F ζ).map (algebraMap F K) ∣ f.map (algebraMap F K) - f'.map (algebraMap F K) := by
  rw [← Polynomial.map_sub]
  refine Polynomial.map_dvd _ (minpoly.dvd F ζ ?_)
  rw [map_sub, h, sub_self]

/-- Equal values at `g * ζ` make `(f - f')(g X)` divisible by the minimal polynomial of `ζ`. -/
theorem minpoly_map_dvd_comp_of_aeval_eq [FiniteDimensional F K] {ζ : K} {g : F}
    {f f' : F[X]} (h : aeval (algebraMap F K g * ζ) f = aeval (algebraMap F K g * ζ) f') :
    (minpoly F ζ).map (algebraMap F K) ∣
      (f.map (algebraMap F K)).comp (C (algebraMap F K g) * X) -
        (f'.map (algebraMap F K)).comp (C (algebraMap F K g) * X) := by
  have hcomp : ∀ p : F[X], (p.map (algebraMap F K)).comp (C (algebraMap F K g) * X) =
      (p.comp (C g * X)).map (algebraMap F K) := by
    intro p
    rw [Polynomial.map_comp]
    simp
  rw [hcomp, hcomp, ← Polynomial.map_sub]
  refine Polynomial.map_dvd _ (minpoly.dvd F ζ ?_)
  rw [map_sub, aeval_comp, aeval_comp]
  simp only [map_mul, aeval_C, aeval_X]
  rw [h, sub_self]

end ResidueSim

end Cryptix.CertiFRI.Zk
