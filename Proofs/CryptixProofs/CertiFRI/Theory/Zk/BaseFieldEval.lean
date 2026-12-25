import Mathlib
import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding

/-!
# Evaluations of base-field blinding polynomials at extension points

A hiding prover commits a column as `f = t + (X ^ N - 1) * b` with `t, b` polynomials over
the base field `F` and `b` of degree below `N` with uniform coefficients. The verifier reads
`f` at points `z` of an extension `K` of `F` (the out-of-domain point and its successor) and at
points `x` of `F` (the query positions). A value in `K` is `d = [K : F]` base-field
coordinates, so a point of `K` costs `d` dimensions of `b`.

## Results

* `evalLin F zs xs n`: the `F`-linear map `r ↦ ((aeval (zs i) (polyOfFin r))ᵢ, (eval (xs j)
  (polyOfFin r))ⱼ)` from `Fin n → F` to `(Fin a → K) × (Fin m → F)`.
* `evalLin_surjective`: it is surjective when every `zs i` generates `K` (its minimal
  polynomial has degree `d`), the minimal polynomials of the `zs i` are pairwise distinct, the
  `xs j` are distinct, `2 ≤ d` and `a * d + m ≤ n`. The polynomials of degree below
  `a * d + m` that vanish at all points are divisible by the product of the minimal
  polynomials and the `X - xs j`, which are pairwise coprime; so the map is injective there,
  and the dimensions agree.
* `blind_eval_uniform`: for every `t`, the evaluations of `t + (X ^ N - 1) * polyOfFin r` at the
  same points, none of them in the trace domain, are exactly uniform for uniform `r`.
* `minpoly_smul_ne`: if `g ∈ F` has no power `g ^ k = 1` with `1 ≤ k ≤ d` and `ζ ≠ 0`, then
  `g • ζ` is not a root of the minimal polynomial of `ζ`. So `ζ` and `g * ζ` have distinct
  minimal polynomials. No Galois theory is used: the roots of `minpoly ζ` would be closed under
  multiplication by `g`, and the orbit of `ζ` would close within `d` steps.
* `natDegree_minpoly_eq_finrank_of_prime`: when `d` is prime, every `ζ` outside the image of `F`
  generates `K`.
* `card_range_algebraMap`: exactly `|F|` elements of `K` lie in the image of `F`.
* `blind_eval_zeta_succ_uniform`: the packaged statement for a prime degree `d`: if `ζ` is not in
  the image of `F`, `g` has order `N ≥ 4` (or more generally no `g ^ k = 1` for `1 ≤ k ≤ d`),
  `ζ ^ N ≠ 1`, `xs` distinct points of `F` off the trace domain and `2 * d + m ≤ N`, then
  `(f ζ, f (g ζ), (f (xs j))ⱼ)` is uniform on `K × K × (Fin m → F)` for every `t`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators IntermediateField

section BaseFieldEval

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

/-- The base-field polynomial of degree `< n` with coefficients `r`, evaluated at the points
`zs` of `K` and the points `xs` of `F`. -/
noncomputable def evalLin {a m : ℕ} (zs : Fin a → K) (xs : Fin m → F) (n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin a → K) × (Fin m → F) :=
  ((LinearMap.pi fun i => (aeval (zs i) : F[X] →ₐ[F] K).toLinearMap).prod
    (LinearMap.pi fun j => (aeval (xs j) : F[X] →ₐ[F] F).toLinearMap)).comp (polyOfFinLin n)

variable {F}

theorem evalLin_apply {a m : ℕ} (zs : Fin a → K) (xs : Fin m → F) {n : ℕ} (r : Fin n → F) :
    evalLin F zs xs n r =
      (fun i => aeval (zs i) (polyOfFin r), fun j => (polyOfFin r).eval (xs j)) := by
  refine Prod.ext (funext fun i => rfl) (funext fun j => ?_)
  change aeval (xs j) (polyOfFin r) = _
  rw [coe_aeval_eq_eval]

/-- The vanishing factors of the points: the minimal polynomials of the `zs i` and the linear
factors `X - xs j`. -/
noncomputable def pointFactor {a m : ℕ} (zs : Fin a → K) (xs : Fin m → F) :
    Fin a ⊕ Fin m → F[X]
  | .inl i => minpoly F (zs i)
  | .inr j => X - C (xs j)

variable [FiniteDimensional F K]

theorem pointFactor_monic {a m : ℕ} (zs : Fin a → K) (xs : Fin m → F) (k : Fin a ⊕ Fin m) :
    (pointFactor zs xs k).Monic := by
  cases k with
  | inl i => exact minpoly.monic (Algebra.IsIntegral.isIntegral (zs i))
  | inr j => exact monic_X_sub_C (xs j)

omit [FiniteDimensional F K] in
theorem pointFactor_natDegree {a m : ℕ} {zs : Fin a → K} (xs : Fin m → F)
    (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K) (k : Fin a ⊕ Fin m) :
    (pointFactor zs xs k).natDegree = Sum.elim (fun _ => finrank F K) (fun _ => 1) k := by
  cases k with
  | inl i => exact hz i
  | inr j => exact natDegree_X_sub_C (xs j)

/-- Distinct monic irreducible polynomials are coprime. -/
theorem isCoprime_of_monic_irreducible {p q : F[X]} (hp : Irreducible p) (hq : Irreducible q)
    (hpm : p.Monic) (hqm : q.Monic) (hne : p ≠ q) : IsCoprime p q := by
  refine (hp.isCoprime_or_dvd q).resolve_right fun hdvd => hne ?_
  exact eq_of_monic_of_associated hpm hqm (associated_of_dvd_dvd hdvd (hp.dvd_symm hq hdvd))

theorem pointFactor_pairwise_coprime {a m : ℕ} {zs : Fin a → K} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K)
    (hzne : ∀ i i', i ≠ i' → minpoly F (zs i) ≠ minpoly F (zs i'))
    (hxs : Function.Injective xs) :
    Pairwise (Function.onFun IsCoprime (pointFactor zs xs)) := by
  have hirr : ∀ i, Irreducible (minpoly F (zs i)) :=
    fun i => minpoly.irreducible (Algebra.IsIntegral.isIntegral (zs i))
  have hlin : ∀ i j, IsCoprime (minpoly F (zs i)) (X - C (xs j)) := by
    intro i j
    refine isCoprime_of_monic_irreducible (hirr i) (irreducible_X_sub_C (xs j))
      (minpoly.monic (Algebra.IsIntegral.isIntegral (zs i))) (monic_X_sub_C (xs j)) ?_
    intro h
    have := congrArg natDegree h
    rw [hz i, natDegree_X_sub_C] at this
    omega
  rintro (i | j) (i' | j') hne
  · exact isCoprime_of_monic_irreducible (hirr i) (hirr i')
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (hzne i i' fun h => hne (by rw [h]))
  · exact hlin i j'
  · exact (hlin i' j).symm
  · exact pairwise_coprime_X_sub_C hxs (fun h => hne (by rw [h]))

/-- A base-field polynomial vanishing at all the points is divisible by the product of the
point factors. -/
theorem prod_pointFactor_dvd {a m : ℕ} {zs : Fin a → K} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K)
    (hzne : ∀ i i', i ≠ i' → minpoly F (zs i) ≠ minpoly F (zs i'))
    (hxs : Function.Injective xs) {p : F[X]} (hpz : ∀ i, aeval (zs i) p = 0)
    (hpx : ∀ j, p.eval (xs j) = 0) :
    (∏ k, pointFactor zs xs k) ∣ p := by
  refine Fintype.prod_dvd_of_coprime (pointFactor_pairwise_coprime hd hz hzne hxs) ?_
  rintro (i | j)
  · exact minpoly.dvd F (zs i) (hpz i)
  · exact dvd_iff_isRoot.mpr (hpx j)

theorem natDegree_prod_pointFactor {a m : ℕ} {zs : Fin a → K} (xs : Fin m → F)
    (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K) :
    (∏ k, pointFactor zs xs k).natDegree = a * finrank F K + m := by
  rw [natDegree_prod_of_monic _ _ fun k _ => pointFactor_monic zs xs k]
  simp only [pointFactor_natDegree xs hz, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- The evaluation map is injective on coefficient vectors of length `a * d + m`. -/
theorem evalLin_injective {a m : ℕ} {zs : Fin a → K} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K)
    (hzne : ∀ i i', i ≠ i' → minpoly F (zs i) ≠ minpoly F (zs i'))
    (hxs : Function.Injective xs) :
    Function.Injective (evalLin F zs xs (a * finrank F K + m)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  rw [evalLin_apply, Prod.mk_eq_zero, funext_iff, funext_iff] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hdvd := prod_pointFactor_dvd hd hz hzne hxs (p := polyOfFin r) hr1 hr2
  have hp0 : polyOfFin r = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_prod_pointFactor xs hz] at hle
    have hlt := (natDegree_lt_iff_degree_lt hne).mpr (degree_polyOfFin_lt r)
    omega
  funext k
  have := congrArg (fun p => p.coeff k.val) hp0
  simpa [coeff_polyOfFin] using this

/-- Padding a coefficient vector with zeros does not change the polynomial. -/
theorem polyOfFin_pad {n₀ n : ℕ} (h : n₀ ≤ n) (r : Fin n₀ → F) :
    polyOfFin (fun k : Fin n => if hk : k.val < n₀ then r ⟨k.val, hk⟩ else 0) = polyOfFin r := by
  ext k
  simp only [coeff_polyOfFin]
  by_cases hk : k < n₀
  · have hkn : k < n := lt_of_lt_of_le hk h
    simp [hkn, hk]
  · by_cases hkn : k < n <;> simp [hkn, hk]

/-- **Surjectivity of base-field evaluation.** If the `zs i` generate `K` and have pairwise
distinct minimal polynomials, the `xs j` are distinct and `a * d + m ≤ n` with
`d = finrank F K ≥ 2`, every value vector is attained by a base-field polynomial of degree
`< n`. -/
theorem evalLin_surjective [Fintype F] {a m n : ℕ} {zs : Fin a → K} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K)
    (hzne : ∀ i i', i ≠ i' → minpoly F (zs i) ≠ minpoly F (zs i'))
    (hxs : Function.Injective xs) (hn : a * finrank F K + m ≤ n) :
    Function.Surjective (evalLin F zs xs n) := by
  have hdim : finrank F (Fin (a * finrank F K + m) → F) =
      finrank F ((Fin a → K) × (Fin m → F)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype,
      Module.finrank_fin_fun]
    simp
  have hsurj0 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (evalLin_injective hd hz hzne hxs)
  intro y
  obtain ⟨r₀, hr₀⟩ := hsurj0 y
  refine ⟨fun k => if hk : k.val < a * finrank F K + m then r₀ ⟨k.val, hk⟩ else 0, ?_⟩
  rw [evalLin_apply, polyOfFin_pad hn, ← evalLin_apply, hr₀]

/-- The base-field blinded polynomial `t + (X ^ N - 1) * polyOfFin r`. -/
noncomputable def blindBase (N : ℕ) (t : F[X]) {b : ℕ} (r : Fin b → F) : F[X] :=
  t + (X ^ N - 1) * polyOfFin r

/-- Multiplication of each coordinate by `(point ^ N - 1)`, as an `F`-linear map. -/
noncomputable def vanishScale {a m : ℕ} (zs : Fin a → K) (xs : Fin m → F) (N : ℕ) :
    ((Fin a → K) × (Fin m → F)) →ₗ[F] (Fin a → K) × (Fin m → F) where
  toFun v := (fun i => ((zs i) ^ N - 1) * v.1 i, fun j => ((xs j) ^ N - 1) * v.2 j)
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [mul_add]
  map_smul' c v := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

omit [FiniteDimensional F K] in
theorem vanishScale_surjective {a m : ℕ} {zs : Fin a → K} {xs : Fin m → F} {N : ℕ}
    (hzN : ∀ i, (zs i) ^ N ≠ 1) (hxN : ∀ j, (xs j) ^ N ≠ 1) :
    Function.Surjective (vanishScale zs xs N) := by
  intro v
  refine ⟨(fun i => ((zs i) ^ N - 1)⁻¹ * v.1 i, fun j => ((xs j) ^ N - 1)⁻¹ * v.2 j), ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact mul_inv_cancel_left₀ (sub_ne_zero.mpr (hzN i)) _
  · exact mul_inv_cancel_left₀ (sub_ne_zero.mpr (hxN j)) _

/-- **Blinded evaluations are uniform.** For every base-field polynomial `t`, the values of
`t + (X ^ N - 1) * b` at the points (`zs i ∈ K`, `xs j ∈ F`, none in the trace domain) are
exactly uniform on `(Fin a → K) × (Fin m → F)` when `b` has uniform coefficients of degree
`< n` and `a * d + m ≤ n`. -/
theorem blind_eval_uniform [Fintype F] [Fintype K] {a m n N : ℕ} (t : F[X]) {zs : Fin a → K}
    {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hz : ∀ i, (minpoly F (zs i)).natDegree = finrank F K)
    (hzne : ∀ i i', i ≠ i' → minpoly F (zs i) ≠ minpoly F (zs i'))
    (hxs : Function.Injective xs) (hn : a * finrank F K + m ≤ n)
    (hzN : ∀ i, (zs i) ^ N ≠ 1) (hxN : ∀ j, (xs j) ^ N ≠ 1) :
    IsUniformPushforward (fun r : Fin n → F =>
      ((fun i => aeval (zs i) (blindBase N t r), fun j => (blindBase N t r).eval (xs j)) :
        (Fin a → K) × (Fin m → F))) := by
  have heq : (fun r : Fin n → F =>
      ((fun i => aeval (zs i) (blindBase N t r), fun j => (blindBase N t r).eval (xs j)) :
        (Fin a → K) × (Fin m → F))) =
      fun r => ((fun i => aeval (zs i) t, fun j => t.eval (xs j)) :
        (Fin a → K) × (Fin m → F)) + ((vanishScale zs xs N).comp (evalLin F zs xs n)) r := by
    funext r
    rw [LinearMap.comp_apply, evalLin_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [blindBase, vanishScale]
    · simp [blindBase, vanishScale]
  rw [heq]
  exact isUniformPushforward_of_linear_surj ((vanishScale zs xs N).comp (evalLin F zs xs n))
    (by
      rw [LinearMap.coe_comp]
      exact (vanishScale_surjective hzN hxN).comp (evalLin_surjective hd hz hzne hxs hn)) _

/-! ### The out-of-domain point and its successor -/

/-- If `g ∈ F` has no power `g ^ k = 1` with `1 ≤ k ≤ d` and `ζ ≠ 0`, then `g * ζ` is not a
root of the minimal polynomial of `ζ`. -/
theorem aeval_mul_minpoly_ne_zero {g : F} {ζ : K} (hζ : ζ ≠ 0) (hg0 : g ≠ 0)
    (hg : ∀ k, 1 ≤ k → k ≤ finrank F K → g ^ k ≠ 1) :
    aeval (algebraMap F K g * ζ) (minpoly F ζ) ≠ 0 := by
  classical
  intro hroot
  set m := minpoly F ζ with hm
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have hmon : m.Monic := minpoly.monic hint
  have hm0 : m ≠ 0 := hmon.ne_zero
  have hpos : 0 < m.natDegree := minpoly.natDegree_pos hint
  set q := m.comp (C g * X) with hq
  have hqζ : aeval ζ q = 0 := by
    rw [hq, aeval_comp]
    simpa using hroot
  obtain ⟨c, hc⟩ := minpoly.dvd F ζ hqζ
  have hdegq : q.natDegree = m.natDegree := by
    rw [hq, natDegree_comp, natDegree_C_mul_X g hg0, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    rw [hc, natDegree_zero] at hdegq
    omega
  have hcdeg : c.natDegree = 0 := by
    have := natDegree_mul hm0 hc0
    rw [← hc, hdegq] at this
    omega
  have hcC : c = C (c.coeff 0) := eq_C_of_natDegree_eq_zero hcdeg
  -- every root of `m` is mapped to a root by multiplication with `g`
  have hstep : ∀ ρ : K, aeval ρ m = 0 → aeval (algebraMap F K g * ρ) m = 0 := by
    intro ρ hρ
    have h1 : aeval ρ q = aeval (algebraMap F K g * ρ) m := by
      rw [hq, aeval_comp]
      simp
    rw [← h1, hc, map_mul, hρ, zero_mul]
  have hpow : ∀ i : ℕ, aeval (algebraMap F K g ^ i * ζ) m = 0 := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, one_mul]
      exact minpoly.aeval F ζ
    | succ i ih =>
      have := hstep _ ih
      rwa [← mul_assoc, ← pow_succ'] at this
  set S := (m.aroots K).toFinset with hS
  have hSmem : ∀ i : ℕ, algebraMap F K g ^ i * ζ ∈ S := by
    intro i
    rw [hS, Multiset.mem_toFinset, mem_aroots]
    exact ⟨hm0, hpow i⟩
  have hScard : S.card ≤ m.natDegree := by
    calc S.card ≤ Multiset.card (m.aroots K) := Multiset.toFinset_card_le _
      _ ≤ (m.map (algebraMap F K)).natDegree := card_roots' _
      _ = m.natDegree := natDegree_map _
  have hdle : m.natDegree ≤ finrank F K := minpoly.natDegree_le ζ
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (m.natDegree + 1)) (t := S)
    (f := fun i => algebraMap F K g ^ i * ζ) (by simp; omega)
    (fun i _ => hSmem i)
  rw [Finset.mem_range] at hi hj
  have hgK : algebraMap F K g ≠ 0 := by simpa using hg0
  have key : ∀ i j : ℕ, i < j → j ≤ m.natDegree →
      algebraMap F K g ^ i * ζ = algebraMap F K g ^ j * ζ → False := by
    intro i j hlt hjle h
    have h2 : algebraMap F K g ^ i * (algebraMap F K g ^ (j - i) - 1) * ζ = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, sub_mul, h, sub_self]
    have h3 : algebraMap F K g ^ (j - i) = 1 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 (pow_ne_zero _ hgK)
        · exact sub_eq_zero.mp h5
      · exact absurd h4 hζ
    have h4 : g ^ (j - i) = 1 := by
      apply (algebraMap F K).injective
      simpa using h3
    exact hg (j - i) (by omega) (by omega) h4
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

/-- Under the same hypotheses `ζ` and `g * ζ` have distinct minimal polynomials. -/
theorem minpoly_mul_ne {g : F} {ζ : K} (hζ : ζ ≠ 0) (hg0 : g ≠ 0)
    (hg : ∀ k, 1 ≤ k → k ≤ finrank F K → g ^ k ≠ 1) :
    minpoly F ζ ≠ minpoly F (algebraMap F K g * ζ) := by
  intro h
  apply aeval_mul_minpoly_ne_zero hζ hg0 hg
  rw [h]
  exact minpoly.aeval F _

/-- In an extension of prime degree, an element outside the image of `F` generates `K`. -/
theorem natDegree_minpoly_of_prime {ζ : K} (hd : (finrank F K).Prime)
    (hζ : ζ ∉ (algebraMap F K).range) :
    (minpoly F ζ).natDegree = finrank F K := by
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  rw [← IntermediateField.adjoin.finrank hint]
  have hdvd : finrank F F⟮ζ⟯ ∣ finrank F K := by
    have := Module.finrank_mul_finrank F F⟮ζ⟯ K
    exact Dvd.intro _ this
  rcases hd.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · rw [IntermediateField.adjoin.finrank hint] at h1
    exact absurd (minpoly.natDegree_eq_one_iff.mp h1) hζ
  · exact h1

omit [FiniteDimensional F K] in
/-- Multiplying by a nonzero base-field element keeps an element outside the image of `F`. -/
theorem mul_not_mem_range {g : F} {ζ : K} (hg0 : g ≠ 0) (hζ : ζ ∉ (algebraMap F K).range) :
    algebraMap F K g * ζ ∉ (algebraMap F K).range := by
  rintro ⟨y, hy⟩
  apply hζ
  refine ⟨g⁻¹ * y, ?_⟩
  rw [map_mul, hy, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simpa using hg0), one_mul]

omit [FiniteDimensional F K] in
/-- Exactly `|F|` elements of `K` lie in the image of `F`. -/
theorem card_range_algebraMap [Fintype F] [DecidableEq K] :
    (Finset.univ.image (algebraMap F K)).card = Fintype.card F := by
  rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]

/-- **The packaged statement for the hiding prover.** In an extension of prime degree `d`, for
`ζ` outside `F` and off the trace domain, `g ∈ F` with no `g ^ k = 1` for `1 ≤ k ≤ d`, query
points `xs` distinct in `F` and off the trace domain, and `2 * d + m ≤ n`: for every `t`, the
values of the blinded column at `ζ`, at `g * ζ` and at the `xs j` are exactly uniform on
`(Fin 2 → K) × (Fin m → F)`. -/
theorem blind_eval_zeta_succ_uniform [Fintype F] [Fintype K] {m n N : ℕ} (t : F[X])
    {g : F} {ζ : K} {xs : Fin m → F}
    (hd : (finrank F K).Prime) (hζ : ζ ∉ (algebraMap F K).range) (hg0 : g ≠ 0)
    (hg : ∀ k, 1 ≤ k → k ≤ finrank F K → g ^ k ≠ 1)
    (hxs : Function.Injective xs) (hn : 2 * finrank F K + m ≤ n)
    (hζN : ζ ^ N ≠ 1) (hgN : g ^ N = 1) (hxN : ∀ j, (xs j) ^ N ≠ 1) :
    IsUniformPushforward (fun r : Fin n → F =>
      ((fun i => aeval (![ζ, algebraMap F K g * ζ] i) (blindBase N t r),
        fun j => (blindBase N t r).eval (xs j)) : (Fin 2 → K) × (Fin m → F))) := by
  have hζ0 : ζ ≠ 0 := fun h => hζ ⟨0, by simp [h]⟩
  have hz : ∀ i, (minpoly F (![ζ, algebraMap F K g * ζ] i)).natDegree = finrank F K := by
    intro i
    fin_cases i
    · exact natDegree_minpoly_of_prime hd hζ
    · exact natDegree_minpoly_of_prime hd (mul_not_mem_range hg0 hζ)
  have hzne : ∀ i i', i ≠ i' →
      minpoly F (![ζ, algebraMap F K g * ζ] i) ≠ minpoly F (![ζ, algebraMap F K g * ζ] i') := by
    intro i i' hii'
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hii'
    · exact minpoly_mul_ne hζ0 hg0 hg
    · exact (minpoly_mul_ne hζ0 hg0 hg).symm
    · exact absurd rfl hii'
  have hzN : ∀ i, (![ζ, algebraMap F K g * ζ] i) ^ N ≠ 1 := by
    intro i
    fin_cases i
    · exact hζN
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_pow, ← map_pow, hgN, map_one, one_mul]
      exact hζN
  exact blind_eval_uniform t (hd.two_le) hz hzne hxs (by omega) hzN hxN

/-- The one-point version (`ζ` only, `d + m ≤ n`), for columns opened at `ζ` alone. -/
theorem blind_eval_zeta_uniform [Fintype F] [Fintype K] {m n N : ℕ} (t : F[X])
    {ζ : K} {xs : Fin m → F}
    (hd : (finrank F K).Prime) (hζ : ζ ∉ (algebraMap F K).range)
    (hxs : Function.Injective xs) (hn : finrank F K + m ≤ n)
    (hζN : ζ ^ N ≠ 1) (hxN : ∀ j, (xs j) ^ N ≠ 1) :
    IsUniformPushforward (fun r : Fin n → F =>
      ((fun i => aeval (![ζ] i) (blindBase N t r),
        fun j => (blindBase N t r).eval (xs j)) : (Fin 1 → K) × (Fin m → F))) := by
  have hz : ∀ i, (minpoly F (![ζ] i)).natDegree = finrank F K := by
    intro i
    fin_cases i
    exact natDegree_minpoly_of_prime hd hζ
  have hzne : ∀ i i', i ≠ i' → minpoly F (![ζ] i) ≠ minpoly F (![ζ] i') := by
    intro i i' hii'
    exact absurd (Subsingleton.elim i i') hii'
  have hzN : ∀ i, (![ζ] i) ^ N ≠ 1 := by
    intro i
    fin_cases i
    exact hζN
  exact blind_eval_uniform t (hd.two_le) hz hzne hxs (by omega) hzN hxN

end BaseFieldEval

end Cryptix.CertiFRI.Zk
