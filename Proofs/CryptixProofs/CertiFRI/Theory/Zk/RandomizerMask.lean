import Mathlib
import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding

/-!
# Randomizer columns mask the DEEP batched polynomial

The hiding prover commits `W` randomizer columns `R_j`, polynomials with uniformly random
coefficients in the base field `F` and degree `< D`. The verifier sees `R_j(ζ) ∈ K` at the
out-of-domain point `ζ` of the extension `K` (`d = [K : F]`, `ζ` generating `K`) and
`R_j(x_i) ∈ F` at the query points `x_i ∈ F`. The FRI batched polynomial contains the DEEP
quotient `G = (R' - R'(ζ)) / (X - ζ)` of the combination `R' = Σ_j c_j R_j`, `c_j ∈ K`.

With `M = minpoly_F(ζ) · Π_i (X - x_i) ∈ F[X]` (degree `n = d + m`) and
`M' = M / (X - ζ) ∈ K[X]`, every `R_j` splits as `R_j = (R_j mod M) + M · (R_j div M)`. The
residue is a function of the openings of `R_j`, while the quotient is uniform and independent
of them; the `K`-combination of the quotients is uniform on `K[X]_{<D-n}` because the `c_j`
span `K` over `F`. Hence, conditioned on the openings, `G` is uniform on an affine space
`G₀(openings) + M' · K[X]_{<D-n}`.

## Results

* `maskModulus ζ xs = M`, `maskQuot ζ xs = M'`, with `map_maskModulus_eq :
  M.map (algebraMap F K) = (X - C ζ) * M'`.
* `maskModulus_dvd`: a base polynomial vanishing at `ζ` and at all `xs i` is divisible by `M`
  (the factors are pairwise coprime because `minpoly F ζ` is irreducible of degree `d ≥ 2`).
* `resEvalLin_bijective`: evaluation at `ζ` and at the `xs i` is an `F`-linear bijection from
  coefficient vectors of length `d + m` onto `K × (Fin m → F)`.
* `modByMonic_maskModulus_eq_resOf`: the residue `p %ₘ M` equals `resOf ζ xs` of the openings
  of `p`; `modByMonic_maskModulus_eq_of_eval_eq`: equal openings give equal residues.
* `maskSplit_bijective`: `r ↦ (openings of r, coefficients of r /ₘ M)` is a bijection from
  `Fin D → F` onto `(K × (Fin m → F)) × (Fin (D - (d + m)) → F)`.
* `rDeep_eq_maskShift_add`: `rDeep R = maskShift (rOpen R) + M' * polyOfFin (maskCoeff R)`.
* `rOpen_maskCoeff_uniform`: `R ↦ (rOpen R, maskCoeff R)` is an exact uniform pushforward
  onto `((Fin W → K) × (Fin W → Fin m → F)) × (Fin (D - (d + m)) → K)`.
* `randomizer_mask_simulation`: for every `Wit` of degree `< D - 1`, the joint law of the
  openings and `Wit + rDeep R` equals the law of
  `(o, u) ↦ (o, (Wit + maskShift o) %ₘ M' + M' * polyOfFin u)` for uniform `(o, u)`; it depends
  on `Wit` only through the residue `(Wit + maskShift o) %ₘ M'`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators

section RandomizerMask

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-! ### The modulus `M` and its cofactor `M'` -/

/-- `M = minpoly F ζ * Π_i (X - xs i)`: the base polynomial vanishing at `ζ` and the `xs i`. -/
noncomputable def maskModulus (ζ : K) {m : ℕ} (xs : Fin m → F) : F[X] :=
  minpoly F ζ * ∏ i, (X - C (xs i))

/-- `M' = M / (X - ζ)` over `K`. -/
noncomputable def maskQuot (ζ : K) {m : ℕ} (xs : Fin m → F) : K[X] :=
  (maskModulus ζ xs).map (algebraMap F K) /ₘ (X - C ζ)

theorem aeval_maskModulus (ζ : K) {m : ℕ} (xs : Fin m → F) :
    aeval ζ (maskModulus ζ xs) = 0 := by
  simp [maskModulus]

theorem eval_maskModulus (ζ : K) {m : ℕ} (xs : Fin m → F) (i : Fin m) :
    (maskModulus ζ xs).eval (xs i) = 0 := by
  rw [maskModulus, eval_mul, eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

theorem map_maskModulus_eq (ζ : K) {m : ℕ} (xs : Fin m → F) :
    (maskModulus ζ xs).map (algebraMap F K) = (X - C ζ) * maskQuot ζ xs := by
  refine (mul_divByMonic_eq_iff_isRoot.mpr ?_).symm
  rw [IsRoot.def, eval_map_algebraMap, aeval_maskModulus]

variable [FiniteDimensional F K]

theorem maskModulus_monic (ζ : K) {m : ℕ} (xs : Fin m → F) : (maskModulus ζ xs).Monic :=
  (minpoly.monic (Algebra.IsIntegral.isIntegral ζ)).mul
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (xs i))

theorem natDegree_maskModulus {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) :
    (maskModulus ζ xs).natDegree = finrank F K + m := by
  rw [maskModulus, (minpoly.monic (Algebra.IsIntegral.isIntegral ζ)).natDegree_mul
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (xs i)),
    natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (xs i), hζ]
  simp

theorem maskQuot_monic (ζ : K) {m : ℕ} (xs : Fin m → F) : (maskQuot ζ xs).Monic := by
  refine (monic_X_sub_C ζ).of_mul_monic_left ?_
  rw [← map_maskModulus_eq]
  exact (maskModulus_monic ζ xs).map _

theorem natDegree_maskQuot {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) :
    (maskQuot ζ xs).natDegree = finrank F K + m - 1 := by
  rw [maskQuot, natDegree_divByMonic _ (monic_X_sub_C ζ), natDegree_map,
    natDegree_maskModulus xs hζ, natDegree_X_sub_C]

/-- A base polynomial vanishing at `ζ` and at every `xs i` is divisible by `M`. -/
theorem maskModulus_dvd {ζ : K} {m : ℕ} {xs : Fin m → F} (hd : 2 ≤ finrank F K)
    (hζ : (minpoly F ζ).natDegree = finrank F K) (hxs : Function.Injective xs) {p : F[X]}
    (hpζ : aeval ζ p = 0) (hpx : ∀ i, p.eval (xs i) = 0) : maskModulus ζ xs ∣ p := by
  have hirr : Irreducible (minpoly F ζ) := minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ)
  have hcop : IsCoprime (minpoly F ζ) (∏ i, (X - C (xs i))) := by
    refine IsCoprime.prod_right fun i _ => hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have := natDegree_le_of_dvd hdvd (X_sub_C_ne_zero (xs i))
    rw [hζ, natDegree_X_sub_C] at this
    omega
  refine hcop.mul_dvd (minpoly.dvd F ζ hpζ) ?_
  exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hxs)
    fun i => dvd_iff_isRoot.mpr (hpx i)

/-- Two base polynomials with the same values at `ζ` and at all `xs i` have the same residue
modulo `M`. -/
theorem modByMonic_maskModulus_eq_of_eval_eq {ζ : K} {m : ℕ} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hζ : (minpoly F ζ).natDegree = finrank F K)
    (hxs : Function.Injective xs) {p q : F[X]} (hpζ : aeval ζ p = aeval ζ q)
    (hpx : ∀ i, p.eval (xs i) = q.eval (xs i)) :
    p %ₘ maskModulus ζ xs = q %ₘ maskModulus ζ xs :=
  modByMonic_eq_of_dvd_sub (maskModulus_monic ζ xs)
    (maskModulus_dvd hd hζ hxs (by rw [map_sub, hpζ, sub_self])
      fun i => by rw [eval_sub, hpx i, sub_self])

/-! ### Residues as functions of the openings -/

/-- Openings at `ζ` and at the `xs i` of the base polynomial with coefficients `r`. -/
noncomputable def resEvalLin (ζ : K) {m : ℕ} (xs : Fin m → F) (n : ℕ) :
    (Fin n → F) →ₗ[F] K × (Fin m → F) :=
  (((aeval ζ : F[X] →ₐ[F] K).toLinearMap).prod
    (LinearMap.pi fun i => (aeval (xs i) : F[X] →ₐ[F] F).toLinearMap)).comp
    (polyOfFinLin (K := F) n)

omit [FiniteDimensional F K] in
theorem resEvalLin_apply (ζ : K) {m : ℕ} (xs : Fin m → F) {n : ℕ} (r : Fin n → F) :
    resEvalLin ζ xs n r = (aeval ζ (polyOfFin r), fun i => (polyOfFin r).eval (xs i)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change aeval (xs i) (polyOfFin r) = _
  rw [coe_aeval_eq_eval]

theorem resEvalLin_injective {ζ : K} {m : ℕ} {xs : Fin m → F} (hd : 2 ≤ finrank F K)
    (hζ : (minpoly F ζ).natDegree = finrank F K) (hxs : Function.Injective xs) :
    Function.Injective (resEvalLin ζ xs (finrank F K + m)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  rw [resEvalLin_apply, Prod.mk_eq_zero, funext_iff] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hdvd := maskModulus_dvd hd hζ hxs hr1 hr2
  have hp0 : polyOfFin r = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_maskModulus xs hζ] at hle
    have hlt := natDegree_polyOfFin_lt (by omega) r
    omega
  funext k
  have := congrArg (fun p => p.coeff k.val) hp0
  simpa [coeff_polyOfFin] using this

theorem resEvalLin_bijective {ζ : K} {m : ℕ} {xs : Fin m → F} (hd : 2 ≤ finrank F K)
    (hζ : (minpoly F ζ).natDegree = finrank F K) (hxs : Function.Injective xs) :
    Function.Bijective (resEvalLin ζ xs (finrank F K + m)) := by
  have hinj := resEvalLin_injective hd hζ hxs
  have hdim : finrank F (Fin (finrank F K + m) → F) = finrank F (K × (Fin m → F)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

open Classical in
/-- The residue polynomial of degree `< d + m` with openings `o`, when it exists. -/
noncomputable def resOf (ζ : K) {m : ℕ} (xs : Fin m → F) (o : K × (Fin m → F)) : F[X] :=
  if h : ∃ r, resEvalLin ζ xs (finrank F K + m) r = o then polyOfFin h.choose else 0

theorem resOf_eq {ζ : K} {m : ℕ} {xs : Fin m → F} (hd : 2 ≤ finrank F K)
    (hζ : (minpoly F ζ).natDegree = finrank F K) (hxs : Function.Injective xs)
    (r : Fin (finrank F K + m) → F) :
    resOf ζ xs (resEvalLin ζ xs _ r) = polyOfFin r := by
  have h : ∃ r', resEvalLin ζ xs (finrank F K + m) r' = resEvalLin ζ xs _ r := ⟨r, rfl⟩
  rw [resOf, dite_eq_left h, resEvalLin_injective hd hζ hxs h.choose_spec]

theorem degree_lt_coe_of_natDegree_lt {R : Type*} [Semiring R] {p : R[X]} {b : ℕ} (_hb : 0 < b)
    (h : p.natDegree < b) : p.degree < b := by
  by_cases hp : p = 0
  · rw [hp, degree_zero]
    exact WithBot.bot_lt_coe b
  · exact (natDegree_lt_iff_degree_lt hp).mp h

omit [FiniteDimensional F K] in
theorem aeval_modByMonic_maskModulus (ζ : K) {m : ℕ} (xs : Fin m → F) (p : F[X]) :
    aeval ζ (p %ₘ maskModulus ζ xs) = aeval ζ p := by
  conv_rhs => rw [← modByMonic_add_div p (maskModulus ζ xs)]
  rw [map_add, map_mul, aeval_maskModulus, zero_mul, add_zero]

omit [FiniteDimensional F K] in
theorem eval_modByMonic_maskModulus (ζ : K) {m : ℕ} (xs : Fin m → F) (p : F[X]) (i : Fin m) :
    (p %ₘ maskModulus ζ xs).eval (xs i) = p.eval (xs i) := by
  conv_rhs => rw [← modByMonic_add_div p (maskModulus ζ xs)]
  rw [eval_add, eval_mul, eval_maskModulus, zero_mul, add_zero]

/-- The residue of `p` modulo `M` is determined by the openings of `p`. -/
theorem modByMonic_maskModulus_eq_resOf {ζ : K} {m : ℕ} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hζ : (minpoly F ζ).natDegree = finrank F K)
    (hxs : Function.Injective xs) (p : F[X]) :
    p %ₘ maskModulus ζ xs = resOf ζ xs (aeval ζ p, fun i => p.eval (xs i)) := by
  have hdeg : (p %ₘ maskModulus ζ xs).degree < (finrank F K + m : ℕ) := by
    have := degree_modByMonic_lt p (maskModulus_monic ζ xs)
    rwa [degree_eq_natDegree (maskModulus_monic ζ xs).ne_zero,
      natDegree_maskModulus xs hζ] at this
  set r : Fin (finrank F K + m) → F := fun k => (p %ₘ maskModulus ζ xs).coeff k.val with hr
  have hpr : polyOfFin r = p %ₘ maskModulus ζ xs := polyOfFin_coeff_eq hdeg
  have hopen : resEvalLin ζ xs _ r = (aeval ζ p, fun i => p.eval (xs i)) := by
    rw [resEvalLin_apply, hpr, aeval_modByMonic_maskModulus]
    exact Prod.ext rfl (funext fun i => eval_modByMonic_maskModulus ζ xs p i)
  rw [← hopen, resOf_eq hd hζ hxs, hpr]

/-! ### Lifting a residue and a quotient to a coefficient vector -/

/-- Coefficients (length `D`) of `polyOfFin r₀ + M * polyOfFin T`. -/
noncomputable def maskLift (ζ : K) {m : ℕ} (xs : Fin m → F) (D : ℕ)
    (r₀ : Fin (finrank F K + m) → F) (T : Fin (D - (finrank F K + m)) → F) : Fin D → F :=
  fun k => (polyOfFin r₀ + maskModulus ζ xs * polyOfFin T).coeff k.val

theorem polyOfFin_maskLift {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) {D : ℕ} (hD : finrank F K + m + 1 ≤ D)
    (r₀ : Fin (finrank F K + m) → F) (T : Fin (D - (finrank F K + m)) → F) :
    polyOfFin (maskLift ζ xs D r₀ T) = polyOfFin r₀ + maskModulus ζ xs * polyOfFin T := by
  refine polyOfFin_coeff_eq (degree_lt_coe_of_natDegree_lt (by omega) ?_)
  have h0 : 0 < finrank F K := Module.finrank_pos
  have h1 := natDegree_polyOfFin_lt (show 0 < finrank F K + m by omega) r₀
  have h2 := natDegree_polyOfFin_lt (show 0 < D - (finrank F K + m) by omega) T
  have h3 := natDegree_mul_le (p := maskModulus ζ xs) (q := polyOfFin T)
  have h4 := natDegree_add_le (polyOfFin r₀) (maskModulus ζ xs * polyOfFin T)
  rw [natDegree_maskModulus xs hζ] at h3
  have := max_le_iff.mp (le_refl (max (polyOfFin r₀).natDegree
    (maskModulus ζ xs * polyOfFin T).natDegree))
  omega

theorem divByMonic_maskLift {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) {D : ℕ} (hD : finrank F K + m + 1 ≤ D)
    (r₀ : Fin (finrank F K + m) → F) (T : Fin (D - (finrank F K + m)) → F) :
    polyOfFin (maskLift ζ xs D r₀ T) /ₘ maskModulus ζ xs = polyOfFin T := by
  rw [polyOfFin_maskLift xs hζ hD]
  refine (div_modByMonic_unique _ _ (maskModulus_monic ζ xs) ⟨rfl, ?_⟩).1
  rw [degree_eq_natDegree (maskModulus_monic ζ xs).ne_zero, natDegree_maskModulus xs hζ]
  exact degree_polyOfFin_lt r₀

theorem resEvalLin_maskLift {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) {D : ℕ} (hD : finrank F K + m + 1 ≤ D)
    (r₀ : Fin (finrank F K + m) → F) (T : Fin (D - (finrank F K + m)) → F) :
    resEvalLin ζ xs D (maskLift ζ xs D r₀ T) = resEvalLin ζ xs _ r₀ := by
  rw [resEvalLin_apply, resEvalLin_apply, polyOfFin_maskLift xs hζ hD]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [aeval_maskModulus]
  · simp [eval_maskModulus]

/-- The coefficients of `p /ₘ M` vanish from index `D - (d + m)` on when `p` has degree
`< D`. -/
theorem natDegree_divByMonic_maskModulus_lt {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) {D : ℕ} (hD : finrank F K + m + 1 ≤ D)
    (r : Fin D → F) :
    (polyOfFin r /ₘ maskModulus ζ xs).natDegree < D - (finrank F K + m) := by
  rw [natDegree_divByMonic _ (maskModulus_monic ζ xs), natDegree_maskModulus xs hζ]
  have := natDegree_polyOfFin_lt (show 0 < D by omega) r
  omega

/-- **Residue/quotient split.** For `d + m + 1 ≤ D`, a coefficient vector of length `D` is
determined by the openings of its polynomial and the coefficients of its quotient by `M`, and
every pair of openings and quotient coefficients occurs. -/
theorem maskSplit_bijective {ζ : K} {m : ℕ} {xs : Fin m → F} (hd : 2 ≤ finrank F K)
    (hζ : (minpoly F ζ).natDegree = finrank F K) (hxs : Function.Injective xs) {D : ℕ}
    (hD : finrank F K + m + 1 ≤ D) :
    Function.Bijective (fun r : Fin D → F =>
      (resEvalLin ζ xs D r,
        fun k : Fin (D - (finrank F K + m)) => (polyOfFin r /ₘ maskModulus ζ xs).coeff k.val)) := by
  constructor
  · intro r r' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [resEvalLin_apply, resEvalLin_apply, Prod.mk.injEq] at h1
    have hres : polyOfFin r %ₘ maskModulus ζ xs = polyOfFin r' %ₘ maskModulus ζ xs := by
      rw [modByMonic_maskModulus_eq_resOf hd hζ hxs, modByMonic_maskModulus_eq_resOf hd hζ hxs,
        h1.1, h1.2]
    have hquot : polyOfFin r /ₘ maskModulus ζ xs = polyOfFin r' /ₘ maskModulus ζ xs := by
      rw [← polyOfFin_coeff_eq (degree_lt_coe_of_natDegree_lt (by omega)
          (natDegree_divByMonic_maskModulus_lt xs hζ hD r)),
        ← polyOfFin_coeff_eq (degree_lt_coe_of_natDegree_lt (by omega)
          (natDegree_divByMonic_maskModulus_lt xs hζ hD r'))]
      exact congrArg polyOfFin (funext fun k => congrFun h2 k)
    have hp : polyOfFin r = polyOfFin r' := by
      rw [← modByMonic_add_div (polyOfFin r) (maskModulus ζ xs),
        ← modByMonic_add_div (polyOfFin r') (maskModulus ζ xs), hres, hquot]
    funext k
    have := congrArg (fun p => p.coeff k.val) hp
    simpa [coeff_polyOfFin] using this
  · rintro ⟨o, T⟩
    obtain ⟨r₀, hr₀⟩ := (resEvalLin_bijective hd hζ hxs).2 o
    refine ⟨maskLift ζ xs D r₀ T, ?_⟩
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only
      rw [resEvalLin_maskLift xs hζ hD, hr₀]
    · simp only
      rw [divByMonic_maskLift xs hζ hD, coeff_polyOfFin, dite_eq_left k.isLt]

/-! ### Randomizer openings, the DEEP quotient and its decomposition -/

/-- Openings of the randomizer columns: values at `ζ` and at the query points. -/
noncomputable def rOpen (ζ : K) {m : ℕ} (xs : Fin m → F) {W D : ℕ} (R : Fin W → Fin D → F) :
    (Fin W → K) × (Fin W → Fin m → F) :=
  (fun j => aeval ζ (polyOfFin (R j)), fun j i => (polyOfFin (R j)).eval (xs i))

/-- The batched randomizer `R' = Σ_j c_j R_j` over `K`. -/
noncomputable def rComb {W D : ℕ} (c : Fin W → K) (R : Fin W → Fin D → F) : K[X] :=
  ∑ j, C (c j) * (polyOfFin (R j)).map (algebraMap F K)

/-- The DEEP quotient `(R' - R'(ζ)) / (X - ζ)`. -/
noncomputable def rDeep (ζ : K) {W D : ℕ} (c : Fin W → K) (R : Fin W → Fin D → F) : K[X] :=
  (rComb c R - C ((rComb c R).eval ζ)) /ₘ (X - C ζ)

/-- The shift `G₀(o)`: the DEEP quotient of the combination of the residues with openings `o`. -/
noncomputable def maskShift (ζ : K) {m : ℕ} (xs : Fin m → F) {W : ℕ} (c : Fin W → K)
    (o : (Fin W → K) × (Fin W → Fin m → F)) : K[X] :=
  (∑ j, C (c j) * (resOf ζ xs (o.1 j, o.2 j)).map (algebraMap F K) -
    C (∑ j, c j * o.1 j)) /ₘ (X - C ζ)

/-- The coefficients of `Σ_j c_j (R_j /ₘ M)`, the uniform part of the DEEP quotient. -/
noncomputable def maskCoeff (ζ : K) {m : ℕ} (xs : Fin m → F) {W : ℕ} (c : Fin W → K)
    (e : ℕ) {D : ℕ} (R : Fin W → Fin D → F) : Fin e → K :=
  fun k => ∑ j, c j * algebraMap F K ((polyOfFin (R j) /ₘ maskModulus ζ xs).coeff k.val)

omit [Algebra F K] [FiniteDimensional F K] in
theorem polyOfFin_add' {D : ℕ} (r r' : Fin D → F) :
    polyOfFin (r + r') = polyOfFin r + polyOfFin r' :=
  (polyOfFinLin (K := F) D).map_add r r'

omit [Algebra F K] [FiniteDimensional F K] in
theorem polyOfFin_sub' {D : ℕ} (r r' : Fin D → F) :
    polyOfFin (r - r') = polyOfFin r - polyOfFin r' :=
  (polyOfFinLin (K := F) D).map_sub r r'

omit [Algebra F K] [FiniteDimensional F K] in
theorem polyOfFin_smul' {D : ℕ} (a : F) (r : Fin D → F) :
    polyOfFin (a • r) = a • polyOfFin r :=
  (polyOfFinLin (K := F) D).map_smul a r

/-- `R ↦ (rOpen R, maskCoeff R)` as an `F`-linear map. -/
noncomputable def maskJointLin (ζ : K) {m : ℕ} (xs : Fin m → F) {W : ℕ} (c : Fin W → K)
    (e D : ℕ) :
    (Fin W → Fin D → F) →ₗ[F] ((Fin W → K) × (Fin W → Fin m → F)) × (Fin e → K) where
  toFun R := (rOpen ζ xs R, maskCoeff ζ xs c e R)
  map_add' R R' := by
    refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => funext fun i => ?_))
      (funext fun k => ?_)
    · simp [rOpen, polyOfFin_add']
    · simp [rOpen, polyOfFin_add']
    · simp [maskCoeff, polyOfFin_add', add_divByMonic, mul_add, Finset.sum_add_distrib]
  map_smul' a R := by
    refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => funext fun i => ?_))
      (funext fun k => ?_)
    · simp [rOpen, polyOfFin_smul']
    · simp [rOpen, polyOfFin_smul']
    · change maskCoeff ζ xs c e (a • R) k = a • maskCoeff ζ xs c e R k
      unfold maskCoeff
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, polyOfFin_smul', smul_divByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul,
        Algebra.smul_def]
      ring

omit [FiniteDimensional F K] in
theorem maskJointLin_apply (ζ : K) {m : ℕ} (xs : Fin m → F) {W : ℕ} (c : Fin W → K)
    (e D : ℕ) (R : Fin W → Fin D → F) :
    maskJointLin ζ xs c e D R = (rOpen ζ xs R, maskCoeff ζ xs c e R) := rfl

/-- `(P + (X - ζ) H) /ₘ (X - ζ) = P /ₘ (X - ζ) + H`. -/
theorem add_mul_X_sub_C_divByMonic (ζ : K) (P H : K[X]) :
    (P + (X - C ζ) * H) /ₘ (X - C ζ) = P /ₘ (X - C ζ) + H := by
  rw [add_divByMonic, mul_divByMonic_cancel_left _ (monic_X_sub_C ζ)]

/-- The combination of the quotients is `polyOfFin (maskCoeff R)`. -/
theorem polyOfFin_maskCoeff {ζ : K} {m : ℕ} (xs : Fin m → F)
    (hζ : (minpoly F ζ).natDegree = finrank F K) {W D : ℕ} (c : Fin W → K)
    (hD : finrank F K + m + 1 ≤ D) (R : Fin W → Fin D → F) :
    polyOfFin (maskCoeff ζ xs c (D - (finrank F K + m)) R) =
      ∑ j, C (c j) * (polyOfFin (R j) /ₘ maskModulus ζ xs).map (algebraMap F K) := by
  ext k
  rw [coeff_polyOfFin, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_map]
  split_ifs with hk
  · rfl
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_divByMonic_maskModulus_lt xs hζ hD (R j)) (not_lt.mp hk)),
      map_zero, mul_zero]

/-- **Decomposition of the DEEP quotient.** `rDeep R = G₀ (rOpen R) + M' * polyOfFin (U R)`
with `G₀ = maskShift` and `U = maskCoeff`. -/
theorem rDeep_eq_maskShift_add {ζ : K} {m : ℕ} {xs : Fin m → F} (hd : 2 ≤ finrank F K)
    (hζ : (minpoly F ζ).natDegree = finrank F K) (hxs : Function.Injective xs) {W D : ℕ}
    (c : Fin W → K) (hD : finrank F K + m + 1 ≤ D) (R : Fin W → Fin D → F) :
    rDeep ζ c R = maskShift ζ xs c (rOpen ζ xs R) +
      maskQuot ζ xs * polyOfFin (maskCoeff ζ xs c (D - (finrank F K + m)) R) := by
  set M := maskModulus ζ xs with hM
  set A : K[X] := ∑ j, C (c j) *
    (resOf ζ xs ((rOpen ζ xs R).1 j, (rOpen ζ xs R).2 j)).map (algebraMap F K) with hA
  set Q : K[X] := ∑ j, C (c j) * (polyOfFin (R j) /ₘ M).map (algebraMap F K) with hQ
  have hres : ∀ j, polyOfFin (R j) %ₘ M =
      resOf ζ xs ((rOpen ζ xs R).1 j, (rOpen ζ xs R).2 j) := fun j =>
    modByMonic_maskModulus_eq_resOf hd hζ hxs _
  have hcomb : rComb c R = A + (X - C ζ) * (maskQuot ζ xs * Q) := by
    rw [rComb, hA, hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← modByMonic_add_div (polyOfFin (R j)) M]
    rw [← hres j, Polynomial.map_add, Polynomial.map_mul, hM, map_maskModulus_eq]
    ring
  have heval : (rComb c R).eval ζ = ∑ j, c j * (rOpen ζ xs R).1 j := by
    simp [rComb, rOpen, eval_finsetSum]
  rw [rDeep, heval, hcomb, add_sub_right_comm, add_mul_X_sub_C_divByMonic, maskShift,
    polyOfFin_maskCoeff xs hζ c hD R]

/-- **Joint uniformity of the openings and the mask.** When the `c_j` span `K` over `F`,
`R ↦ (rOpen R, maskCoeff R)` is an exact uniform pushforward. -/
theorem rOpen_maskCoeff_uniform [Fintype F] [Fintype K] {ζ : K} {m : ℕ} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hζ : (minpoly F ζ).natDegree = finrank F K)
    (hxs : Function.Injective xs) {W D : ℕ} {c : Fin W → K}
    (hc : Submodule.span F (Set.range c) = ⊤) (hD : finrank F K + m + 1 ≤ D) :
    IsUniformPushforward (fun R : Fin W → Fin D → F =>
      (rOpen ζ xs R, maskCoeff ζ xs c (D - (finrank F K + m)) R)) := by
  set e := D - (finrank F K + m) with he
  have hsurj : Function.Surjective (maskJointLin ζ xs c e D) := by
    rintro ⟨⟨oz, ox⟩, u⟩
    have hres : ∀ j, ∃ r₀ : Fin (finrank F K + m) → F,
        resEvalLin ζ xs _ r₀ = (oz j, ox j) := fun j =>
      (resEvalLin_bijective hd hζ hxs).2 _
    choose r₀ hr₀ using hres
    have hcomb : ∀ k : Fin e, ∃ t : Fin W → F, ∑ j, t j • c j = u k := fun k =>
      (Submodule.mem_span_range_iff_exists_fun F).mp (by rw [hc]; exact Submodule.mem_top)
    choose t ht using hcomb
    refine ⟨fun j => maskLift ζ xs D (r₀ j) (fun k => t k j), ?_⟩
    rw [maskJointLin_apply]
    refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => funext fun i => ?_))
      (funext fun k => ?_)
    · have := congrArg Prod.fst ((resEvalLin_maskLift xs hζ hD (r₀ j) (fun k => t k j)).trans
        (hr₀ j))
      rw [resEvalLin_apply] at this
      exact this
    · have := congrFun (congrArg Prod.snd
        ((resEvalLin_maskLift xs hζ hD (r₀ j) (fun k => t k j)).trans (hr₀ j))) i
      rw [resEvalLin_apply] at this
      exact this
    · simp only [maskCoeff]
      rw [← ht k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [divByMonic_maskLift xs hζ hD, coeff_polyOfFin, dite_eq_left k.isLt, Algebra.smul_def,
        mul_comm]
  have h := isUniformPushforward_of_linear_surj _ hsurj 0
  simp only [zero_add] at h
  exact h

/-- **Simulation of the masked FRI polynomial.** For every `Wit` of degree `< D - 1`, the joint
law of the randomizer openings and `Wit + rDeep R` is the law of
`(o, u) ↦ (o, (Wit + G₀ o) %ₘ M' + M' * polyOfFin u)` for uniform `(o, u)`. The latter depends
on `Wit` only through the residue `(Wit + G₀ o) %ₘ M'`. -/
theorem randomizer_mask_simulation [Fintype F] [Fintype K] {ζ : K} {m : ℕ} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hζ : (minpoly F ζ).natDegree = finrank F K)
    (hxs : Function.Injective xs) {W D : ℕ} {c : Fin W → K}
    (hc : Submodule.span F (Set.range c) = ⊤) (hD : finrank F K + m + 1 ≤ D)
    (Wit : K[X]) (hWit : Wit.natDegree < D - 1)
    (y : ((Fin W → K) × (Fin W → Fin m → F)) × K[X]) :
    unifMass (fun R : Fin W → Fin D → F => (rOpen ζ xs R, Wit + rDeep ζ c R)) y =
      unifMass (fun ou : ((Fin W → K) × (Fin W → Fin m → F)) ×
          (Fin (D - (finrank F K + m)) → K) =>
        (ou.1, (Wit + maskShift ζ xs c ou.1) %ₘ maskQuot ζ xs +
          maskQuot ζ xs * polyOfFin ou.2)) y := by
  set e := D - (finrank F K + m) with he
  set M' := maskQuot ζ xs with hM'
  let Ω := ((Fin W → K) × (Fin W → Fin m → F)) × (Fin e → K)
  let h : Ω → ((Fin W → K) × (Fin W → Fin m → F)) × K[X] := fun ou =>
    (ou.1, Wit + maskShift ζ xs c ou.1 + M' * polyOfFin ou.2)
  let V : (Fin W → K) × (Fin W → Fin m → F) → Fin e → K := fun o k =>
    ((Wit + maskShift ζ xs c o) /ₘ M').coeff k.val
  have hshift : ∀ o, (maskShift ζ xs c o).natDegree < D - 1 := by
    intro o
    rw [maskShift, natDegree_divByMonic _ (monic_X_sub_C ζ), natDegree_X_sub_C]
    have h1 : (∑ j, C (c j) * (resOf ζ xs (o.1 j, o.2 j)).map (algebraMap F K) -
        C (∑ j, c j * o.1 j)).natDegree ≤ finrank F K + m := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine natDegree_C_mul_le _ _ |>.trans ?_
      rw [natDegree_map]
      by_cases h : ∃ r, resEvalLin ζ xs (finrank F K + m) r = (o.1 j, o.2 j)
      · rw [resOf, dite_eq_left h]
        exact (natDegree_polyOfFin_lt (by omega) _).le
      · rw [resOf, dite_eq_right h, natDegree_zero]
        exact Nat.zero_le _
    omega
  have hV : ∀ o, polyOfFin (V o) = (Wit + maskShift ζ xs c o) /ₘ M' := by
    intro o
    refine polyOfFin_coeff_eq (degree_lt_coe_of_natDegree_lt (by omega) ?_)
    rw [natDegree_divByMonic _ (maskQuot_monic ζ xs), natDegree_maskQuot xs hζ]
    have := natDegree_add_le Wit (maskShift ζ xs c o)
    have := hshift o
    omega
  let σ : Ω ≃ Ω :=
    { toFun := fun ou => (ou.1, ou.2 - V ou.1)
      invFun := fun ou => (ou.1, ou.2 + V ou.1)
      left_inv := fun ou => by simp
      right_inv := fun ou => by simp }
  have hJ : ∀ z : Ω, unifMass (fun R : Fin W → Fin D → F =>
      (rOpen ζ xs R, maskCoeff ζ xs c e R)) z = unifMass (id : Ω → Ω) z := fun z =>
    (rOpen_maskCoeff_uniform hd hζ hxs hc hD z).trans (isUniformPushforward_id z).symm
  have hσ : ∀ z : Ω, unifMass σ z = unifMass (id : Ω → Ω) z := fun z =>
    (isUniformPushforward_of_equiv σ z).trans (isUniformPushforward_id z).symm
  have hL : (fun R : Fin W → Fin D → F => (rOpen ζ xs R, Wit + rDeep ζ c R)) =
      h ∘ fun R => (rOpen ζ xs R, maskCoeff ζ xs c e R) := by
    funext R
    simp only [Function.comp_apply, h]
    rw [rDeep_eq_maskShift_add hd hζ hxs c hD R, add_assoc]
  have hR : (fun ou : Ω => (ou.1, (Wit + maskShift ζ xs c ou.1) %ₘ M' + M' * polyOfFin ou.2)) =
      h ∘ σ := by
    funext ou
    simp only [Function.comp_apply, h, σ, Equiv.coe_fn_mk]
    refine Prod.ext rfl ?_
    simp only
    rw [polyOfFin_sub', hV]
    linear_combination modByMonic_add_div (Wit + maskShift ζ xs c ou.1) M'
  change unifMass _ y = unifMass (fun ou : Ω =>
    (ou.1, (Wit + maskShift ζ xs c ou.1) %ₘ M' + M' * polyOfFin ou.2)) y
  rw [hL, hR, unifMass_comp_eq_of_eq hJ h y, unifMass_comp_eq_of_eq hσ h y]

end RandomizerMask

end Cryptix.CertiFRI.Zk
