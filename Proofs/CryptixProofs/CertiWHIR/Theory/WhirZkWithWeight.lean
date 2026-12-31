import CryptixProofs.CertiWHIR.Theory.WhirZk
import CryptixProofs.CertiFRI.P3.GoldilocksExt5

/-!
# Standalone HVZK for `verifyWhirZkWithWeightWith` (No `hwLo`, `ExtraMaskOpening`, Unindexed 64B Salts)

Closes Red-Team A1 Part 2 and A5 for `Cryptix.CertiWHIR.verifyWhirZkWithWeightWith ... (some em)`
(the live `F9 05` Hop-4 ZK WHIR verifier with `ExtraMaskOpening`), eliminating the obsolete
`hwLo : ∀ j ≥ N, wTarget j = 0` hypothesis of `WhirZk.lean`:

1. **Exact `hwLo`-Free Algebraic Factorization (`realZkWithWeightView_eq_comp`):**
   Because `targetsExt[c] = ⟨wTarget, P_{c,ext}⟩` and `em.rDots[c] = ⟨wMsb, P_{c,ext}⟩` already
   include the upper-half MSB randomizer `rs_c` contributions, for **any** `ρ ≠ 0`, **any**
   `wTarget, wMsb : Fin (2 * N) → K`, and **any** `msbCoord` / `msbWeights`:
   * `r0Mask i = ρ⁻¹ * (h_ext(ι x_i) - ∑ γ^c ι(r0Wit c i))`
   * `maskTarget = ρ⁻¹ * (⟨wTarget, h_ext⟩ - ∑ γ^c targetsExt[c])`
   * `em.maskEval = ρ⁻¹ * (⟨wMsb, h_ext⟩ - ∑ γ^c em.rDots[c])`
   hold identically **without `hwLo`**.

2. **Prefix/Suffix Split (`r_pref := rs_c[0..S-1]`, `r_suff := rs_c[S..N-1]`):**
   Splitting each base-field MSB randomizer at `S = em.msbWeights.size` (`k₀ + S ≤ N`, matching
   `validateHop4ZkLayout` in `Hop4Air.lean`):
   * `em.rDots[c]` depends solely on `r_pref` (witness-free and independent of `r_suff`).
   * **Case `msbCoord = 0` (`whir_zk_with_weight_msbZero_tvDist_zero`):**
     Exact `tvDist = 0` **unconditionally** for every `evalPoint` and every `msbWeights : Fin S → K`
     via `shiftedEvalLin_surjective` on `r_suff` of length `N - S ≥ k₀`.
   * **Case `msbCoord ≠ 0` (`z_m_sh ≠ 0`, live `F9 05`):**
     - **Exact algebraic `tvDist = 0` (`whir_zk_with_weight_msbNeZero_tvDist_zero`):** holds whenever
       `ρ ≠ 0`, `msbCoord ≠ 0`, `k₀ + S ≤ N`, and `SuffixKerSurj` holds (`A_eq(ker(A_coset)) = K`,
       i.e., `r_suff ↦ ⟨eq(evalPoint)[S..N-1], ι ∘ r_suff⟩` restricted to `ker(A_coset)` is
       surjective onto `K`).
     - **Explicit Random-`evalPoint` Bad-Event Bound (`unifProb_not_suffixKerSurj_le`):**
       Using the degree-`k₀` base-field vanishing polynomial `Z(X) = ∏ (X - xs_i)` shifted into
       the `t` single-bit high blocks `2^b * 2^i` (`S ≤ 2^b`, `k₀ < 2^b`, `m = b + t`), multilinear
       Schwartz–Zippel on the low `b` coordinates, and `K₀`-hyperplane double-counting on the high
       `t` coordinates, the bad-`evalPoint` probability is at most
       `(b + t) / |K| + (∑_{j < d} |K₀|^j) * (|K₀|^(d-1) / |K|)^t`
       (hence `≤ (b + t) / |K| + (∑_{j < d} |K₀|^j) * (|K₀|^(d-1) / (|K| - 1))^t`).
     - **Concrete Goldilocks `Fp5Model` Margin (`fp5_bad_evalPoint_bound_le_pow315`,
       `fp5_bad_evalPoint_bound_le_pow314`):**
       For `p = 2^64 - 2^32 + 1`, `d = 5`, and any `(b, t)` with `b + t ≤ 23` and `t ≥ 11`
       (covering BOTH `m = 22, b = 11, t = 11` and Option A `m = 23, b = 11, t = 12`),
       the bad-challenge probability and expected algebraic TV distance are `≤ 1 / 2^315`
       (hence strictly `< 1 / 2^314` via `one_div_two_pow_succ_lt`).

3. **Shipped Unindexed 64B-Salt Merkle Hiding (`UnindexedSaltedAns`, Red-Team A5):**
   Combines exact algebraic HVZK (both `msbCoord = 0` and `msbCoord ≠ 0` + marginalized bound) with
   `salted_leaf_unindexed_rom_indistinguishable` giving explicit two-term advantage
   `N_RO * L_unopened / 2^512 + L_unopened * (L - 1) / 2^512` (`≤ 1 / 2^355` for `L ≤ 2^28`,
   `N_RO ≤ 2^128`), ready for `WhirExt5Sound.lean` to instantiate for Hop-4 `F9 05` (`v7-J` & `CDHZ25`).
-/

namespace Cryptix.CertiWHIR.WhirZkWithWeight

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Zk
  Cryptix.CertiFRI.P3 Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirZk
open scoped BigOperators

/-! ## 1. General `unifProb` / `tvDist` Helpers & `hwLo`-Free Algebraic Factorization -/

section AlgebraicFactorization

/-- Total variation distance between any two finite pushforward distributions is at most `1`. -/
theorem tvDist_le_one {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂] [Fintype α]
    (F₁ : Ω₁ → α) (F₂ : Ω₂ → α) : tvDist F₁ F₂ ≤ 1 := by
  unfold tvDist
  have hle : ∑ y : α, |unifMass F₁ y - unifMass F₂ y| ≤
      ∑ y : α, (unifMass F₁ y + unifMass F₂ y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := unifMass_nonneg F₁ y
    have h2 := unifMass_nonneg F₂ y
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, sum_unifMass, sum_unifMass] at hle
  linarith

theorem unifProb_nonneg {Ω α : Type*} [Fintype Ω] (F : Ω → α) (E : α → Prop) :
    0 ≤ unifProb F E := by
  classical
  unfold unifProb
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

theorem unifProb_mono {Ω α : Type*} [Fintype Ω] (F : Ω → α) {E₁ E₂ : α → Prop}
    (h : ∀ y, E₁ y → E₂ y) : unifProb F E₁ ≤ unifProb F E₂ := by
  classical
  unfold unifProb
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  by_cases h1 : E₁ (F ω)
  · simp [h1, h _ h1]
  · simp [h1]
    split_ifs <;> norm_num

theorem unifProb_or_le {Ω α : Type*} [Fintype Ω] (F : Ω → α) (E₁ E₂ : α → Prop) :
    unifProb F (fun y => E₁ y ∨ E₂ y) ≤ unifProb F E₁ + unifProb F E₂ := by
  classical
  unfold unifProb
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  by_cases h1 : E₁ (F ω) <;> by_cases h2 : E₂ (F ω) <;> simp [h1, h2]

theorem unifProb_id_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (E : Ω₂ → Prop) :
    unifProb (id : Ω₂ → Ω₂) E = unifProb (id : Ω₁ → Ω₁) (fun x => E (e x)) := by
  classical
  unfold unifProb
  rw [Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem unifProb_id_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    unifProb (id : α × β → α × β) (fun p => E p.1) = unifProb (id : α → α) E := by
  classical
  unfold unifProb
  simp only [id_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have hsum : (∑ x : α, ∑ _y : β, if E x then (1 : ℝ) else 0) =
      (Fintype.card β : ℝ) * ∑ x : α, if E x then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ)]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_left _ _ hβ

theorem unifProb_id_prod_snd {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (E : β → Prop) :
    unifProb (id : α × β → α × β) (fun p => E p.2) = unifProb (id : β → β) E := by
  classical
  unfold unifProb
  simp only [id_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have hsum : (∑ _x : α, ∑ y : β, if E y then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ) * ∑ y : β, if E y then (1 : ℝ) else 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_left _ _ hα

/-- Pre-composing a uniform pushforward with a bijection preserves uniformity. -/
theorem isUniformPushforward_equiv_comp {Ω₁ Ω₂ α : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (e : Ω₁ ≃ Ω₂) {F : Ω₂ → α} (hF : IsUniformPushforward (F ∘ e)) :
    IsUniformPushforward F := by
  classical
  intro y
  have hy := hF y
  unfold unifMass at hy ⊢
  rw [← Fintype.card_congr e]
  rw [← Fintype.sum_equiv e (fun ω₁ => if (F ∘ e) ω₁ = y then (1 : ℝ) else 0)
    (fun ω₂ => if F ω₂ = y then (1 : ℝ) else 0) (fun _ => rfl)]
  exact hy

/-- Universe-polymorphic coordinate projection uniformity on `Fin m → α`. -/
theorem isUniformPushforward_proj_fin_univ {m : ℕ} {α : Type*} [DecidableEq α]
    [Fintype α] [Nonempty α] (i : Fin m) :
    IsUniformPushforward (fun f : Fin m → α => f i) := by
  refine isUniformPushforward_of_const_filter_card _ ((Fintype.card α) ^ (m - 1)) fun s => ?_
  let e : {f : Fin m → α // f i = s} ≃ ({j : Fin m // j ≠ i} → α) :=
    { toFun := fun ⟨f, _⟩ j => f j.1
      invFun := fun g => ⟨fun j => if h : j = i then s else g ⟨j, h⟩, by simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext j; dsimp only
        split_ifs with h
        · subst h; exact hf.symm
        · rfl
      right_inv := fun g => by funext ⟨j, hj⟩; simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

/-- Shifted scaled evaluation linear map `r ↦ ((xs i) ^ E * (polyOfFin r).eval (xs i))_{i : Fin k}`
on degree-`< D` polynomials (`r : Fin D → K`). -/
noncomputable def shiftedEvalLin {K : Type*} [Field K] (E D : ℕ) {k : ℕ} (xs : Fin k → K) :
    (Fin D → K) →ₗ[K] (Fin k → K) where
  toFun r i := (xs i) ^ E * (polyOfFin r).eval (xs i)
  map_add' r₁ r₂ := by
    ext i
    simp [eval_polyOfFin, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c r := by
    ext i
    simp only [eval_polyOfFin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Surjectivity of `shiftedEvalLin`:** whenever `k ≤ D`, `xs : Fin k → K` is injective, and
`∀ i, xs i ≠ 0`, `shiftedEvalLin E D xs` is surjective onto `Fin k → K`. -/
theorem shiftedEvalLin_surjective {K : Type*} [Field K] [DecidableEq K]
    {E D k : ℕ} (hkD : k ≤ D) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    Function.Surjective (shiftedEvalLin E D xs) := by
  intro y
  let y' : Fin k → K := fun i => ((xs i) ^ E)⁻¹ * y i
  obtain ⟨r, hr⟩ := evalVecLin_surjective (b := D) hkD hxs y'
  refine ⟨r, ?_⟩
  ext i
  have hpow : (xs i) ^ E ≠ 0 := pow_ne_zero E (hnz i)
  change (xs i) ^ E * (evalVecLin (b := D) xs r i) = y i
  rw [hr]
  dsimp only [y']
  rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- Inner product on `Fin (2 * N) → K`. -/
def dot2N {K : Type*} [CommRing K] {N : ℕ} (w v : Fin (2 * N) → K) : K :=
  ∑ j : Fin (2 * N), w j * v j

/-- Exact linearity of `dot2N` on `combinedVirtualPoly` — holds for **EVERY** weight vector
`w : Fin (2 * N) → K` with **NO** `hwLo` lower-half restriction! -/
theorem dot2N_combinedVirtualPoly {K₀ K : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N : ℕ}
    (fs rs : Fin C → Fin N → K₀) (g : Fin (2 * N) → K)
    (w : Fin (2 * N) → K) (γ ρ : K) :
    dot2N w (combinedVirtualPoly ι fs rs g γ ρ) =
      (∑ c : Fin C, γ ^ c.val * dot2N w (msbLiftCoeffs ι (fs c) (rs c))) +
        ρ * dot2N w g := by
  unfold dot2N combinedVirtualPoly
  have hterm : ∀ j : Fin (2 * N),
      w j * ((∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j) + ρ * g j) =
        (∑ c : Fin C, γ ^ c.val * (w j * msbLiftCoeffs ι (fs c) (rs c) j)) +
          ρ * (w j * g j) := fun j => by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => by ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]

/-- Exact evaluation linearity of `polyOfFin (combinedVirtualPoly ...)` at embedded base-field
coset points `ι x`. -/
theorem eval_polyOfFin_combinedVirtualPoly {K₀ K : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N : ℕ}
    (fs rs : Fin C → Fin N → K₀) (g : Fin (2 * N) → K) (x : K₀) (γ ρ : K) :
    (polyOfFin (combinedVirtualPoly ι fs rs g γ ρ)).eval (ι x) =
      (∑ c : Fin C, γ ^ c.val * ι ((msbBlindPoly N (polyOfFin (fs c)) (rs c)).eval x)) +
        ρ * (polyOfFin g).eval (ι x) := by
  simp_rw [← eval_polyOfFin_msbLiftCoeffs ι (fs _) (rs _) x]
  simp only [eval_polyOfFin, combinedVirtualPoly]
  have hterm : ∀ j : Fin (2 * N),
      ((∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j) + ρ * g j) *
          (ι x) ^ j.val =
        (∑ c : Fin C, γ ^ c.val * (msbLiftCoeffs ι (fs c) (rs c) j * (ι x) ^ j.val)) +
          ρ * (g j * (ι x) ^ j.val) := fun j => by
    rw [add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => by ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]

/-- Real prover's full 7-component algebraic view for `verifyWhirZkWithWeightWith ... (some em)`:
1. `r0Wit : Fin C → Fin k₀ → K₀` — Round-0 base-field witness leaves;
2. `targetsExt : Fin C → K` — `⟨wTarget, P_{c,ext}⟩` (including upper-half `rs_c`!);
3. `rDots : Fin C → K` — `em.rDots[c] = ⟨wMsb, P_{c,ext}⟩`;
4. `r0Mask : Fin k₀ → K` — Round-0 `g_ext` leaves;
5. `maskTarget : K` — `⟨wTarget, g_ext⟩`;
6. `maskEval : K` — `em.maskEval = ⟨wMsb, g_ext⟩`;
7. `rest : RestView` — arbitrary deterministic downstream Round-`0..R` view `round1ToR (h_ext)`. -/
noncomputable def realZkWithWeightView
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (fs : Fin C → Fin N → K₀) (xs : Fin k₀ → K₀)
    (wTarget wMsb : Fin (2 * N) → K) (γ ρ : K)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K)) :
    (Fin C → Fin k₀ → K₀) × (Fin C → K) × (Fin C → K) ×
      (Fin k₀ → K) × K × K × RestView :=
  ( fun c i => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
    fun c => dot2N wTarget (msbLiftCoeffs ι (fs c) (p.1 c)),
    fun c => dot2N wMsb (msbLiftCoeffs ι (fs c) (p.1 c)),
    fun i => (polyOfFin p.2).eval (ι (xs i)),
    dot2N wTarget p.2,
    dot2N wMsb p.2,
    round1ToR (combinedVirtualPoly ι fs p.1 p.2 γ ρ) )

/-- Witness-free deterministic algebraic reconstruction of the full 7-component view from
`((r0Wit, targetsExt, rDots), h_ext)` for ANY `wTarget, wMsb` and `ρ ≠ 0` (NO `hwLo`!). -/
noncomputable def reconstructZkWithWeightView
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (xs : Fin k₀ → K₀) (wTarget wMsb : Fin (2 * N) → K) (γ ρ : K)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (q : ((Fin C → Fin k₀ → K₀) × (Fin C → K) × (Fin C → K)) × (Fin (2 * N) → K)) :
    (Fin C → Fin k₀ → K₀) × (Fin C → K) × (Fin C → K) ×
      (Fin k₀ → K) × K × K × RestView :=
  ( q.1.1,
    q.1.2.1,
    q.1.2.2,
    fun i => ρ⁻¹ * ((polyOfFin q.2).eval (ι (xs i)) -
      ∑ c : Fin C, γ ^ c.val * ι (q.1.1 c i)),
    ρ⁻¹ * (dot2N wTarget q.2 - ∑ c : Fin C, γ ^ c.val * q.1.2.1 c),
    ρ⁻¹ * (dot2N wMsb q.2 - ∑ c : Fin C, γ ^ c.val * q.1.2.2 c),
    round1ToR q.2 )

/-- **Exact `hwLo`-Free Factorization Identity (`realZkWithWeightView_eq_comp`):**
For **ANY** `wTarget, wMsb : Fin (2 * N) → K` (with NO `∀ j ≥ N, wTarget j = 0` hypothesis!)
and any `ρ ≠ 0`, `realZkWithWeightView` factors identically through `reconstructZkWithWeightView`
composed with `((r0Wit, targetsExt, rDots), h_ext)`! -/
theorem realZkWithWeightView_eq_comp
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N k₀ : ℕ}
    (fs : Fin C → Fin N → K₀) (xs : Fin k₀ → K₀)
    (wTarget wMsb : Fin (2 * N) → K) (γ : K) {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → K) → RestView) :
    realZkWithWeightView ι fs xs wTarget wMsb γ ρ round1ToR =
      reconstructZkWithWeightView ι xs wTarget wMsb γ ρ round1ToR ∘
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          ((fun c i => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
            fun c => dot2N wTarget (msbLiftCoeffs ι (fs c) (p.1 c)),
            fun c => dot2N wMsb (msbLiftCoeffs ι (fs c) (p.1 c))),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
  funext ⟨rs, g⟩
  simp only [realZkWithWeightView, reconstructZkWithWeightView, Function.comp_apply,
    Prod.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [eval_polyOfFin_combinedVirtualPoly, add_sub_cancel_left, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  · rw [dot2N_combinedVirtualPoly, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  · rw [dot2N_combinedVirtualPoly, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]

end AlgebraicFactorization

/-! ## 2. Prefix/Suffix Split (`r_pref : Fin S → K₀`, `r_suff : Fin (N - S) → K₀`) & Weight Shapes -/

section PrefixSuffixSplit

/-- Bijection `Fin S ⊕ Fin (N - S) ≃ Fin N` splitting `Fin N` at `S ≤ N`. -/
def finSumEquivSplit {N S : ℕ} (hSN : S ≤ N) : Fin S ⊕ Fin (N - S) ≃ Fin N where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr j => ⟨S + j.val, by omega⟩
  invFun a :=
    if h : a.val < S then .inl ⟨a.val, h⟩
    else .inr ⟨a.val - S, by omega⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr j =>
      have hge : ¬ (S + j.val < S) := by omega
      simp [hge]
  right_inv a := by
    by_cases h : a.val < S
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

/-- Bijection `(Fin S → α) × (Fin (N - S) → α) ≃ (Fin N → α)` splitting a length-`N`
base-field MSB randomizer `r` into its `S`-slot prefix `r_pref` and `(N - S)`-slot suffix `r_suff`. -/
def vecSplitEquiv {α : Type*} {N S : ℕ} (hSN : S ≤ N) :
    (Fin S → α) × (Fin (N - S) → α) ≃ (Fin N → α) where
  toFun p a := if h : a.val < S then p.1 ⟨a.val, h⟩ else p.2 ⟨a.val - S, by omega⟩
  invFun r := (fun a => r ⟨a.val, by omega⟩, fun j => r ⟨S + j.val, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun a => ?_) (funext fun j => ?_)
    · simp [a.isLt]
    · have hge : ¬ (S + j.val < S) := by omega
      simp [hge]
  right_inv r := by
    funext a
    by_cases h : a.val < S
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega

/-- Exact split of `(msbBlindPoly N (polyOfFin f) r).eval x` into `(f, r_pref)` shift plus
`x ^ (N + S) * (polyOfFin r_suff).eval x`. -/
theorem eval_msbBlindPoly_vecSplit {K₀ : Type*} [Field K₀] {N S : ℕ} (hSN : S ≤ N)
    (f : Fin N → K₀) (rPref : Fin S → K₀) (rSuff : Fin (N - S) → K₀) (x : K₀) :
    (msbBlindPoly N (polyOfFin f) (vecSplitEquiv hSN (rPref, rSuff))).eval x =
      ((polyOfFin f).eval x + x ^ N * (polyOfFin rPref).eval x) +
        x ^ (N + S) * (polyOfFin rSuff).eval x := by
  simp only [msbBlindPoly, eval_add, eval_mul, eval_pow, eval_X]
  rw [add_assoc]
  congr 1
  rw [eval_polyOfFin, ← Equiv.sum_comp (finSumEquivSplit hSN), Fintype.sum_sum_type]
  have hlo : ∑ a : Fin S,
      vecSplitEquiv hSN (rPref, rSuff) (finSumEquivSplit hSN (.inl a)) *
        x ^ (finSumEquivSplit hSN (.inl a)).val =
      (polyOfFin rPref).eval x := by
    rw [eval_polyOfFin]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [finSumEquivSplit, vecSplitEquiv, a.isLt]
  have hhi : ∑ j : Fin (N - S),
      vecSplitEquiv hSN (rPref, rSuff) (finSumEquivSplit hSN (.inr j)) *
        x ^ (finSumEquivSplit hSN (.inr j)).val =
      x ^ S * (polyOfFin rSuff).eval x := by
    rw [eval_polyOfFin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (S + j.val < S) := by omega
    simp only [finSumEquivSplit, Equiv.coe_fn_mk, vecSplitEquiv, hge, ↓reduceDIte,
      Nat.add_sub_cancel_left, pow_add]
    ring
  rw [hlo, hhi, mul_add, pow_add]
  ring

/-- Lifted MSB-half sparse weight vector (`N + off ↦ msbWeights off` for `off < S`, `0` elsewhere),
matching `Cryptix.CertiWHIR.evalMsbSparseWeight` and `ExtraMaskOpening.msbWeights`. -/
def msbSparseWeights {K : Type*} [Zero K] {N S : ℕ} (_hSN : S ≤ N)
    (msbWeights : Fin S → K) : Fin (2 * N) → K :=
  fun j =>
    if N ≤ j.val then
      if h2 : j.val - N < S then msbWeights ⟨j.val - N, h2⟩ else 0
    else 0

/-- `dot2N (msbSparseWeights hSN msbWeights) (msbLiftCoeffs ι f r)` depends **ONLY** on the
prefix `r[0..S-1]` (completely independent of both the witness `f` and suffix `r[S..N-1]`). -/
theorem dot2N_msbSparseWeights {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K)
    {N S : ℕ} (hSN : S ≤ N) (msbWeights : Fin S → K) (f r : Fin N → K₀) :
    dot2N (msbSparseWeights hSN msbWeights) (msbLiftCoeffs ι f r) =
      ∑ a : Fin S, msbWeights a * ι (r ⟨a.val, by omega⟩) := by
  unfold dot2N
  rw [← Equiv.sum_comp (finSumEquivTwoMul N), Fintype.sum_sum_type]
  have hlo : ∑ a : Fin N,
      msbSparseWeights hSN msbWeights (finSumEquivTwoMul N (.inl a)) *
        msbLiftCoeffs ι f r (finSumEquivTwoMul N (.inl a)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hlt : ¬ (N ≤ a.val) := by omega
    simp [finSumEquivTwoMul, msbSparseWeights, hlt]
  rw [hlo, zero_add]
  rw [← Equiv.sum_comp (finSumEquivSplit hSN), Fintype.sum_sum_type]
  have hsuff : ∑ j : Fin (N - S),
      msbSparseWeights hSN msbWeights (finSumEquivTwoMul N (.inr (finSumEquivSplit hSN (.inr j)))) *
        msbLiftCoeffs ι f r (finSumEquivTwoMul N (.inr (finSumEquivSplit hSN (.inr j)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hge1 : N ≤ N + (S + j.val) := by omega
    simp [finSumEquivTwoMul, finSumEquivSplit, msbSparseWeights, hge1]
  rw [hsuff, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hge1 : N ≤ N + a.val := by omega
  have hlt1 : ¬ (N + a.val < N) := by omega
  simp [finSumEquivTwoMul, finSumEquivSplit, msbSparseWeights, msbLiftCoeffs, hge1, hlt1]

/-- Split equality-weight vector on `Fin (2 * N)` with lower half `(1 - msbCoord) * wEval` and
upper half `msbCoord * wEval` (for `N = 2 ^ m` and `wEval = eqWeights evalPoint`, this equals
`eq(Fin.snoc evalPoint msbCoord, ·)` identically). -/
def eqHalfWeights {K : Type*} [CommRing K] {N : ℕ}
    (wEval : Fin N → K) (msbCoord : K) : Fin (2 * N) → K :=
  fun j =>
    if h : j.val < N then (1 - msbCoord) * wEval ⟨j.val, h⟩
    else msbCoord * wEval ⟨j.val - N, by omega⟩

/-- Exact prefix/suffix split of `dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι f r)`. -/
theorem dot2N_eqHalfWeights_vecSplit {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K)
    {N S : ℕ} (hSN : S ≤ N) (wEval : Fin N → K) (msbCoord : K)
    (f : Fin N → K₀) (rPref : Fin S → K₀) (rSuff : Fin (N - S) → K₀) :
    dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι f (vecSplitEquiv hSN (rPref, rSuff))) =
      ((1 - msbCoord) * (∑ a : Fin N, wEval a * ι (f a)) +
        msbCoord * (∑ a : Fin S, wEval ⟨a.val, by omega⟩ * ι (rPref a))) +
        msbCoord * (∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (rSuff j)) := by
  unfold dot2N
  rw [← Equiv.sum_comp (finSumEquivTwoMul N), Fintype.sum_sum_type]
  have hlo : ∑ a : Fin N,
      eqHalfWeights wEval msbCoord (finSumEquivTwoMul N (.inl a)) *
        msbLiftCoeffs ι f (vecSplitEquiv hSN (rPref, rSuff)) (finSumEquivTwoMul N (.inl a)) =
      (1 - msbCoord) * (∑ a : Fin N, wEval a * ι (f a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [finSumEquivTwoMul, Equiv.coe_fn_mk, eqHalfWeights, msbLiftCoeffs, a.isLt,
      ↓reduceDIte]
    ring
  have hhi : ∑ b : Fin N,
      eqHalfWeights wEval msbCoord (finSumEquivTwoMul N (.inr b)) *
        msbLiftCoeffs ι f (vecSplitEquiv hSN (rPref, rSuff)) (finSumEquivTwoMul N (.inr b)) =
      msbCoord * (∑ a : Fin S, wEval ⟨a.val, by omega⟩ * ι (rPref a)) +
        msbCoord * (∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (rSuff j)) := by
    rw [← Equiv.sum_comp (finSumEquivSplit hSN), Fintype.sum_sum_type, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hge : ¬ (N + a.val < N) := by omega
      simp only [finSumEquivTwoMul, finSumEquivSplit, Equiv.coe_fn_mk, eqHalfWeights,
        msbLiftCoeffs, vecSplitEquiv, hge, ↓reduceDIte, Nat.add_sub_cancel_left, a.isLt]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hge1 : ¬ (N + (S + j.val) < N) := by omega
      have hge2 : ¬ (S + j.val < S) := by omega
      simp only [finSumEquivTwoMul, finSumEquivSplit, Equiv.coe_fn_mk, eqHalfWeights,
        msbLiftCoeffs, vecSplitEquiv, hge1, hge2, ↓reduceDIte, Nat.add_sub_cancel_left]
      ring
  rw [hlo, hhi, add_assoc]

/-- When `msbCoord = 0`, `dot2N (eqHalfWeights wEval 0) (msbLiftCoeffs ι f r)` equals the
witness-only lower-half evaluation `∑ a : Fin N, wEval a * ι (f a)` independently of `r`. -/
theorem dot2N_eqHalfWeights_zero {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K)
    {N : ℕ} (wEval : Fin N → K) (f r : Fin N → K₀) :
    dot2N (eqHalfWeights wEval 0) (msbLiftCoeffs ι f r) =
      ∑ a : Fin N, wEval a * ι (f a) := by
  have h := dot2N_eqHalfWeights_vecSplit ι (Nat.zero_le N) wEval 0 f
    ((vecSplitEquiv (Nat.zero_le N)).symm r).1 ((vecSplitEquiv (Nat.zero_le N)).symm r).2
  simpa using h

end PrefixSuffixSplit

/-! ## 3. Case `msbCoord = 0`: Unconditional Exact `tvDist = 0` HVZK -/

section CaseMsbZero

/-- Witness-free simulator for `verifyWhirZkWithWeightWith ... (some em)` when `msbCoord = 0`:
takes only the public targets `targets : Fin C → K` and `msbWeights : Fin S → K` (NO witness `fs`),
samples uniform `(uPref, uR0)` per column and uniform `uH : Fin (2 * N) → K`, sets
`sim_rDots c = ∑ a : Fin S, msbWeights a * ι (uPref c a)`, and deterministically reconstructs
`(r0Mask, maskTarget, maskEval, round1ToR uH)`. -/
noncomputable def simZkWithWeightMsbZeroView
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N)
    (xs : Fin k₀ → K₀) (wEval : Fin N → K) (msbWeights : Fin S → K)
    (targets : Fin C → K) (γ ρ : K)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (u : (Fin C → (Fin S → K₀) × (Fin k₀ → K₀)) × (Fin (2 * N) → K)) :
    (Fin C → Fin k₀ → K₀) × (Fin C → K) × (Fin C → K) ×
      (Fin k₀ → K) × K × K × RestView :=
  reconstructZkWithWeightView ι xs (eqHalfWeights wEval 0) (msbSparseWeights hSN msbWeights)
    γ ρ round1ToR
    ((fun c => (u.1 c).2,
      targets,
      fun c => ∑ a : Fin S, msbWeights a * ι ((u.1 c).1 a)),
     u.2)

/-- Single-column joint uniformity of `(r_pref, r0Wit)` whenever `k₀ + S ≤ N`, `xs` injective,
and `∀ i, xs i ≠ 0` (`shiftedEvalLin_surjective` on `r_suff` of length `N - S ≥ k₀`). -/
theorem msbZero_col_pref_r0Wit_uniform
    {K₀ : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    {N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (f : Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0) :
    IsUniformPushforward
      (fun r : Fin N → K₀ =>
        ((fun a : Fin S => r ⟨a.val, by omega⟩),
         (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin f) r).eval (xs i)))) := by
  refine isUniformPushforward_equiv_comp (vecSplitEquiv hSN) ?_
  have heq :
      (fun r : Fin N → K₀ =>
        ((fun a : Fin S => r ⟨a.val, by omega⟩),
         (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin f) r).eval (xs i)))) ∘
        (vecSplitEquiv hSN) =
      (fun p : (Fin S → K₀) × (Fin (N - S) → K₀) =>
        (p.1,
         (fun i : Fin k₀ => (polyOfFin f).eval (xs i) + (xs i) ^ N * (polyOfFin p.1).eval (xs i)) +
           shiftedEvalLin (N + S) (N - S) xs p.2)) := by
    funext ⟨rPref, rSuff⟩
    refine Prod.ext (funext fun a => ?_) (funext fun i => ?_)
    · simp [vecSplitEquiv]
    · simp only [Function.comp_apply, Pi.add_apply, shiftedEvalLin, LinearMap.coe_mk, AddHom.coe_mk]
      exact eval_msbBlindPoly_vecSplit hSN f rPref rSuff (xs i)
  rw [heq]
  refine isUniformPushforward_fiberwise id
    (fun rPref rSuff =>
      (fun i : Fin k₀ => (polyOfFin f).eval (xs i) + (xs i) ^ N * (polyOfFin rPref).eval (xs i)) +
        shiftedEvalLin (N + S) (N - S) xs rSuff)
    isUniformPushforward_id (fun rPref => ?_)
  exact isUniformPushforward_of_linear_surj (shiftedEvalLin (N + S) (N - S) xs)
    (shiftedEvalLin_surjective (by omega : k₀ ≤ N - S) hxs hnz) _

/-- Multi-column joint uniformity of `(fun c => (r_pref c, r0Wit c), h_ext)` whenever
`k₀ + S ≤ N`, `xs` injective, `xs i ≠ 0`, and `ρ ≠ 0`. -/
theorem msbZero_core_uniform
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (fs : Fin C → Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (γ : K) {ρ : K} (hρ : ρ ≠ 0) :
    IsUniformPushforward
      (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
        (fun c : Fin C =>
          ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
           (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i))),
         combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
  refine isUniformPushforward_fiberwise
    (fun rs : Fin C → Fin N → K₀ => fun c : Fin C =>
      ((fun a : Fin S => rs c ⟨a.val, by omega⟩),
       (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (rs c)).eval (xs i))))
    (fun rs g => combinedVirtualPoly ι fs rs g γ ρ)
    (isUniformPushforward_pi _ fun c => msbZero_col_pref_r0Wit_uniform hSN hkS (fs c) hxs hnz)
    (fun rs => ?_)
  let W : Fin (2 * N) → K := fun j => ∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j
  exact isUniformPushforward_of_equiv (affineScaleEquiv W hρ)

/-- **Unconditional Exact `tvDist = 0` for `(r0Wit, rDots, h_ext)` (`msbCoord = 0`):**
holds for **every** `evalPoint` and **every** `msbWeights : Fin S → K` whenever `k₀ + S ≤ N`
and `ρ ≠ 0`. -/
theorem msbZero_r0Wit_rDots_hExt_tvDist_zero
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (fs : Fin C → Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (msbWeights : Fin S → K) (γ : K) {ρ : K} (hρ : ρ ≠ 0) :
    tvDist
      (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
        (fun c i => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
         fun c => dot2N (msbSparseWeights hSN msbWeights) (msbLiftCoeffs ι (fs c) (p.1 c)),
         combinedVirtualPoly ι fs p.1 p.2 γ ρ))
      (fun u : (Fin C → (Fin S → K₀) × (Fin k₀ → K₀)) × (Fin (2 * N) → K) =>
        (fun c => (u.1 c).2,
         fun c => ∑ a : Fin S, msbWeights a * ι ((u.1 c).1 a),
         u.2)) = 0 := by
  have hunif := msbZero_core_uniform ι hSN hkS fs hxs hnz γ hρ
  have hmass : ∀ y,
      unifMass
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C =>
            ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
             (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i))),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) y =
      unifMass (id : ((Fin C → (Fin S → K₀) × (Fin k₀ → K₀)) × (Fin (2 * N) → K)) → _) y :=
    fun y => (hunif y).trans (isUniformPushforward_id y).symm
  let post : (Fin C → (Fin S → K₀) × (Fin k₀ → K₀)) × (Fin (2 * N) → K) →
      (Fin C → Fin k₀ → K₀) × (Fin C → K) × (Fin (2 * N) → K) :=
    fun u => (fun c => (u.1 c).2, fun c => ∑ a : Fin S, msbWeights a * ι ((u.1 c).1 a), u.2)
  have hcomp :
      (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
        (fun c i => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i),
         fun c => dot2N (msbSparseWeights hSN msbWeights) (msbLiftCoeffs ι (fs c) (p.1 c)),
         combinedVirtualPoly ι fs p.1 p.2 γ ρ)) =
      post ∘ (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
        (fun c : Fin C =>
          ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
           (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i))),
         combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
    funext ⟨rs, g⟩
    refine Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl)
    exact dot2N_msbSparseWeights ι hSN msbWeights (fs c) (rs c)
  rw [hcomp]
  exact tvDist_comp_eq_zero_of_eq hmass post

/-- **Case `msbCoord = 0` Standalone Full-View `verifyWhirZkWithWeightWith` Exact `tvDist = 0`:**
holds **unconditionally** for every `wEval : Fin N → K`, every `msbWeights : Fin S → K`,
`k₀ + S ≤ N`, `ρ ≠ 0`, and any downstream `round1ToR : (Fin (2 * N) → K) → RestView`. -/
theorem whir_zk_with_weight_msbZero_tvDist_zero
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (fs : Fin C → Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wEval : Fin N → K) (msbWeights : Fin S → K)
    (targets : Fin C → K) (htargets : ∀ c : Fin C, targets c = ∑ a : Fin N, wEval a * ι (fs c a))
    (γ : K) {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → K) → RestView) :
    tvDist
      (realZkWithWeightView ι fs xs (eqHalfWeights wEval 0) (msbSparseWeights hSN msbWeights)
        γ ρ round1ToR)
      (simZkWithWeightMsbZeroView ι hSN xs wEval msbWeights targets γ ρ round1ToR) = 0 := by
  have hunif := msbZero_core_uniform ι hSN hkS fs hxs hnz γ hρ
  have hmass : ∀ y,
      unifMass
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C =>
            ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
             (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i))),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) y =
      unifMass (id : ((Fin C → (Fin S → K₀) × (Fin k₀ → K₀)) × (Fin (2 * N) → K)) → _) y :=
    fun y => (hunif y).trans (isUniformPushforward_id y).symm
  have hcomp :
      realZkWithWeightView ι fs xs (eqHalfWeights wEval 0) (msbSparseWeights hSN msbWeights)
        γ ρ round1ToR =
      simZkWithWeightMsbZeroView ι hSN xs wEval msbWeights targets γ ρ round1ToR ∘
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C =>
            ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
             (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i))),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
    rw [realZkWithWeightView_eq_comp ι fs xs _ _ γ hρ round1ToR]
    funext ⟨rs, g⟩
    dsimp only [Function.comp_apply, simZkWithWeightMsbZeroView]
    congr 1
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun c => ?_) (funext fun c => ?_))) rfl
    · dsimp only
      rw [dot2N_eqHalfWeights_zero, htargets c]
    · dsimp only
      exact dot2N_msbSparseWeights ι hSN msbWeights (fs c) (rs c)
  rw [hcomp]
  exact tvDist_comp_eq_zero_of_eq hmass _

end CaseMsbZero

/-! ## 4. Case `msbCoord ≠ 0` (`z_m_sh ≠ 0`, Live `F9 05`): Exact Algebraic `tvDist = 0` -/

section CaseMsbNeZero

/-- **Suffix-Kernel Surjectivity (`A_eq(ker(A_coset)) = K`):**
for every target `y : K`, there exists a base-field suffix randomizer `u : Fin (N - S) → K₀`
whose polynomial vanishes at all `k₀` Round-0 coset points `xs` (`A_coset u = 0`) and whose
upper-half equality inner product `⟨wEval[S..N-1], ι ∘ u⟩` equals `y`. -/
def SuffixKerSurj {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K)
    {N S k₀ : ℕ} (hSN : S ≤ N) (xs : Fin k₀ → K₀) (wEval : Fin N → K) : Prop :=
  ∀ y : K, ∃ u : Fin (N - S) → K₀,
    (∀ i : Fin k₀, (polyOfFin u).eval (xs i) = 0) ∧
    (∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (u j)) = y

/-- Characterization of `ker(A_coset)`: when all coset points `xs i` are nonzero,
`shiftedEvalLin (N + S) (N - S) xs u = 0 ↔ ∀ i, (polyOfFin u).eval (xs i) = 0`. -/
theorem shiftedEvalLin_eq_zero_iff {K₀ : Type*} [Field K₀] {N S k₀ : ℕ}
    {xs : Fin k₀ → K₀} (hnz : ∀ i : Fin k₀, xs i ≠ 0) (u : Fin (N - S) → K₀) :
    shiftedEvalLin (N + S) (N - S) xs u = 0 ↔ ∀ i : Fin k₀, (polyOfFin u).eval (xs i) = 0 := by
  constructor
  · intro h i
    have hi : (xs i) ^ (N + S) * (polyOfFin u).eval (xs i) = 0 := congrFun h i
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero (N + S) (hnz i))
  · intro h
    ext i
    simp [shiftedEvalLin, h i]

/-- Witness-free simulator for `verifyWhirZkWithWeightWith ... (some em)` when `msbCoord ≠ 0`:
does not depend on `fs` OR even `targets`! Samples uniform `(uPref, uR0, uTargetExt)` per column
and uniform `uH : Fin (2 * N) → K`, sets `sim_rDots c = ∑ a, msbWeights a * ι (uPref c a)`, and
deterministically reconstructs `(r0Mask, maskTarget, maskEval, round1ToR uH)`. -/
noncomputable def simZkWithWeightMsbNeZeroView
    {K₀ K RestView : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N)
    (xs : Fin k₀ → K₀) (wEval : Fin N → K) (msbCoord : K) (msbWeights : Fin S → K)
    (γ ρ : K) (round1ToR : (Fin (2 * N) → K) → RestView)
    (u : (Fin C → (Fin S → K₀) × (Fin k₀ → K₀) × K) × (Fin (2 * N) → K)) :
    (Fin C → Fin k₀ → K₀) × (Fin C → K) × (Fin C → K) ×
      (Fin k₀ → K) × K × K × RestView :=
  reconstructZkWithWeightView ι xs (eqHalfWeights wEval msbCoord) (msbSparseWeights hSN msbWeights)
    γ ρ round1ToR
    ((fun c => (u.1 c).2.1,
      fun c => (u.1 c).2.2,
      fun c => ∑ a : Fin S, msbWeights a * ι ((u.1 c).1 a)),
     u.2)

/-- Single-column joint uniformity of `(r_pref, r0Wit, targetsExt)` whenever `k₀ + S ≤ N`,
`msbCoord ≠ 0`, `xs` injective and nonzero, and `SuffixKerSurj ι hSN xs wEval`. -/
theorem msbNeZero_col_uniform
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (f : Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wEval : Fin N → K) {msbCoord : K} (hmsb : msbCoord ≠ 0)
    (hSurj : SuffixKerSurj ι hSN xs wEval) :
    IsUniformPushforward
      (fun r : Fin N → K₀ =>
        ((fun a : Fin S => r ⟨a.val, by omega⟩),
         (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin f) r).eval (xs i)),
         dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι f r))) := by
  let _ : Algebra K₀ K := ι.toAlgebra
  let Ljoint : (Fin (N - S) → K₀) →ₗ[K₀] (Fin k₀ → K₀) × K :=
    { toFun := fun rSuff =>
        (shiftedEvalLin (N + S) (N - S) xs rSuff,
         msbCoord * ∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (rSuff j))
      map_add' := fun u v => by
        refine Prod.ext (map_add (shiftedEvalLin (N + S) (N - S) xs) u v) ?_
        simp only [Pi.add_apply, Prod.snd_add, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        refine Prod.ext (map_smul (shiftedEvalLin (N + S) (N - S) xs) c u) ?_
        change msbCoord * ∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (c * u j) =
          ι c * (msbCoord * ∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (u j))
        simp only [map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hLjoint_surj : Function.Surjective Ljoint := by
    rintro ⟨v, w⟩
    obtain ⟨u₁, hu₁⟩ :=
      shiftedEvalLin_surjective (E := N + S) (D := N - S) (by omega : k₀ ≤ N - S) hxs hnz v
    let curVal : K := msbCoord * ∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (u₁ j)
    obtain ⟨u₂, hu₂_ker, hu₂_eq⟩ := hSurj (msbCoord⁻¹ * (w - curVal))
    refine ⟨u₁ + u₂, ?_⟩
    rw [map_add]
    refine Prod.ext ?_ ?_
    · have hu₂0 : shiftedEvalLin (N + S) (N - S) xs u₂ = 0 :=
        (shiftedEvalLin_eq_zero_iff hnz u₂).mpr hu₂_ker
      change shiftedEvalLin (N + S) (N - S) xs u₁ + shiftedEvalLin (N + S) (N - S) xs u₂ = v
      rw [hu₁, hu₂0, add_zero]
    · change curVal + msbCoord * (∑ j : Fin (N - S), wEval ⟨S + j.val, by omega⟩ * ι (u₂ j)) = w
      rw [hu₂_eq, ← mul_assoc, mul_inv_cancel₀ hmsb, one_mul, add_sub_cancel]
  refine isUniformPushforward_equiv_comp (vecSplitEquiv hSN) ?_
  let shiftOf : (Fin S → K₀) → (Fin k₀ → K₀) × K := fun rPref =>
    (fun i : Fin k₀ => (polyOfFin f).eval (xs i) + (xs i) ^ N * (polyOfFin rPref).eval (xs i),
     (1 - msbCoord) * (∑ a : Fin N, wEval a * ι (f a)) +
       msbCoord * (∑ a : Fin S, wEval ⟨a.val, by omega⟩ * ι (rPref a)))
  have heq :
      (fun r : Fin N → K₀ =>
        ((fun a : Fin S => r ⟨a.val, by omega⟩),
         (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin f) r).eval (xs i)),
         dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι f r))) ∘
        (vecSplitEquiv hSN) =
      (fun p : (Fin S → K₀) × (Fin (N - S) → K₀) => (p.1, shiftOf p.1 + Ljoint p.2)) := by
    funext ⟨rPref, rSuff⟩
    refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp [vecSplitEquiv]
    · simp only [Function.comp_apply, Prod.fst_add, Pi.add_apply, shiftOf, Ljoint,
        LinearMap.coe_mk, AddHom.coe_mk, shiftedEvalLin]
      exact eval_msbBlindPoly_vecSplit hSN f rPref rSuff (xs i)
    · simp only [Function.comp_apply, Prod.snd_add, shiftOf, Ljoint,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact dot2N_eqHalfWeights_vecSplit ι hSN wEval msbCoord f rPref rSuff
  rw [heq]
  exact isUniformPushforward_fiberwise id (fun rPref rSuff => shiftOf rPref + Ljoint rSuff)
    isUniformPushforward_id
    (fun rPref => isUniformPushforward_of_linear_surj Ljoint hLjoint_surj (shiftOf rPref))

/-- Multi-column joint uniformity of `(fun c => (r_pref c, r0Wit c, targetsExt c), h_ext)`
whenever `msbCoord ≠ 0`, `ρ ≠ 0`, `k₀ + S ≤ N`, and `SuffixKerSurj ι hSN xs wEval`. -/
theorem msbNeZero_core_uniform
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (fs : Fin C → Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wEval : Fin N → K) {msbCoord : K} (hmsb : msbCoord ≠ 0)
    (hSurj : SuffixKerSurj ι hSN xs wEval)
    (γ : K) {ρ : K} (hρ : ρ ≠ 0) :
    IsUniformPushforward
      (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
        (fun c : Fin C =>
          ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
           (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i)),
           dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι (fs c) (p.1 c))),
         combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
  refine isUniformPushforward_fiberwise
    (fun rs : Fin C → Fin N → K₀ => fun c : Fin C =>
      ((fun a : Fin S => rs c ⟨a.val, by omega⟩),
       (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (rs c)).eval (xs i)),
       dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι (fs c) (rs c))))
    (fun rs g => combinedVirtualPoly ι fs rs g γ ρ)
    (isUniformPushforward_pi _ fun c =>
      msbNeZero_col_uniform ι hSN hkS (fs c) hxs hnz wEval hmsb hSurj)
    (fun rs => ?_)
  let W : Fin (2 * N) → K := fun j => ∑ c : Fin C, γ ^ c.val * msbLiftCoeffs ι (fs c) (rs c) j
  exact isUniformPushforward_of_equiv (affineScaleEquiv W hρ)

/-- **Case `msbCoord ≠ 0` (`z_m_sh ≠ 0`, Live `F9 05`) Exact Algebraic `tvDist = 0` HVZK:**
Whenever `ρ ≠ 0`, `msbCoord ≠ 0`, `k₀ + S ≤ N`, `xs` are distinct nonzero base-field coset points,
and `SuffixKerSurj ι hSN xs wEval` (`A_eq(ker(A_coset)) = K`), the entire 7-component view
`(r0Wit, targetsExt, rDots, r0Mask, maskTarget, maskEval, round1ToR h_ext)` of
`verifyWhirZkWithWeightWith ... (some em)` has **EXACT `tvDist = 0`** against the witness-free
simulator `simZkWithWeightMsbNeZeroView` (with **NO `hwLo`** hypothesis!). -/
theorem whir_zk_with_weight_msbNeZero_tvDist_zero
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C N S k₀ : ℕ} (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (fs : Fin C → Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wEval : Fin N → K) {msbCoord : K} (hmsb : msbCoord ≠ 0)
    (msbWeights : Fin S → K)
    (hSurj : SuffixKerSurj ι hSN xs wEval)
    (γ : K) {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → K) → RestView) :
    tvDist
      (realZkWithWeightView ι fs xs (eqHalfWeights wEval msbCoord)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbNeZeroView ι hSN xs wEval msbCoord msbWeights γ ρ round1ToR) = 0 := by
  have hunif := msbNeZero_core_uniform ι hSN hkS fs hxs hnz wEval hmsb hSurj γ hρ
  have hmass : ∀ y,
      unifMass
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C =>
            ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
             (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i)),
             dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι (fs c) (p.1 c))),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) y =
      unifMass (id : ((Fin C → (Fin S → K₀) × (Fin k₀ → K₀) × K) × (Fin (2 * N) → K)) → _) y :=
    fun y => (hunif y).trans (isUniformPushforward_id y).symm
  have hcomp :
      realZkWithWeightView ι fs xs (eqHalfWeights wEval msbCoord)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR =
      simZkWithWeightMsbNeZeroView ι hSN xs wEval msbCoord msbWeights γ ρ round1ToR ∘
        (fun p : (Fin C → Fin N → K₀) × (Fin (2 * N) → K) =>
          (fun c : Fin C =>
            ((fun a : Fin S => p.1 c ⟨a.val, by omega⟩),
             (fun i : Fin k₀ => (msbBlindPoly N (polyOfFin (fs c)) (p.1 c)).eval (xs i)),
             dot2N (eqHalfWeights wEval msbCoord) (msbLiftCoeffs ι (fs c) (p.1 c))),
           combinedVirtualPoly ι fs p.1 p.2 γ ρ)) := by
    rw [realZkWithWeightView_eq_comp ι fs xs _ _ γ hρ round1ToR]
    funext ⟨rs, g⟩
    dsimp only [Function.comp_apply, simZkWithWeightMsbNeZeroView]
    congr 1
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun c => ?_))) rfl
    dsimp only
    exact dot2N_msbSparseWeights ι hSN msbWeights (fs c) (rs c)
  rw [hcomp]
  exact tvDist_comp_eq_zero_of_eq hmass _

end CaseMsbNeZero

/-! ## 5. Random-`evalPoint` Bad-Challenge Bound (`SuffixKerSurj` Fails With Prob `< 2^{-314}`) -/

section RandomEvalPointBound

/-- Multilinear equality weights `a ↦ eq(bits(a), z)` on `Fin (2 ^ m)`. -/
def eqWeights {K : Type*} [CommRing K] {m : ℕ} (z : Fin m → K) : Fin (2 ^ m) → K :=
  fun a => eqPoly (fun i : Fin m => bitF (a.val.testBit i.val)) z

private theorem natOfBits_testBit : ∀ (m n : ℕ), n < 2 ^ m →
    natOfBits (fun i : Fin m => n.testBit i.val) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    simp [natOfBits]; omega
  | m + 1, n, hn => by
    have hcons : (fun i : Fin (m + 1) => n.testBit i.val) =
        Fin.cons (n.testBit 0) (fun j : Fin m => (n / 2).testBit j.val) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [Nat.testBit_succ]
    rw [hcons, natOfBits_cons]
    have hlt : n / 2 < 2 ^ m := by
      rw [pow_succ'] at hn; omega
    rw [natOfBits_testBit m (n / 2) hlt, Nat.testBit_zero]
    have hmod : (if decide (n % 2 = 1) = true then 1 else 0) = n % 2 := by
      by_cases h : n % 2 = 1
      · simp [h]
      · have : n % 2 = 0 := by omega
        simp [this]
    rw [hmod]
    omega

/-- Little-endian binary encoding equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)`. -/
def bitsEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun b := ⟨natOfBits b, natOfBits_lt b⟩
  invFun a i := a.val.testBit i.val
  left_inv b := by
    induction m with
    | zero => ext i; exact Fin.elim0 i
    | succ m ih =>
      have hb : b = Fin.cons (b 0) (b ∘ Fin.succ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      ext i
      dsimp only
      rw [hb, natOfBits_cons]
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, Fin.cons_zero, Nat.testBit_zero]
        cases b 0 <;> simp
      · intro j
        simp only [Fin.val_succ, Fin.cons_succ, Function.comp_apply, Nat.testBit_succ]
        have hdiv : ((if b 0 then 1 else 0) + 2 * natOfBits (b ∘ Fin.succ)) / 2 =
            natOfBits (b ∘ Fin.succ) := by
          cases b 0
          · simp
          · simp; omega
        rw [hdiv]
        exact congrFun (ih (b ∘ Fin.succ)) j
  right_inv a := Fin.ext (natOfBits_testBit m a.val a.isLt)

private theorem testBit_add_two_pow_lt {m a k : ℕ} (hk : k < m) :
    (a + 2 ^ m).testBit k = a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add]; congr 1; omega
  have hdiv : (a + 2 ^ m) / 2 ^ k = a / 2 ^ k + 2 ^ (m - k) := by
    rw [hpow, mul_comm (2 ^ k) (2 ^ (m - k)),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  have heven : 2 ∣ 2 ^ (m - k) := dvd_pow_self 2 (by omega)
  obtain ⟨q, hq⟩ := heven
  rw [hdiv, hq, Nat.add_mul_mod_self_left]

private theorem testBit_two_pow_mul_add_lt {b h l k : ℕ} (hk : k < b) :
    (2 ^ b * h + l).testBit k = l.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by rw [← pow_add]; congr 1; omega
  have hdiv : (2 ^ b * h + l) / 2 ^ k = l / 2 ^ k + 2 ^ (b - k) * h := by
    rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos k), add_comm]
  have heven : 2 ∣ 2 ^ (b - k) * h := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) h
  obtain ⟨q, hq⟩ := heven
  rw [hdiv, hq, Nat.add_mul_mod_self_left]

/-- `eqHalfWeights (eqWeights evalPoint) msbCoord` equals `eq(bits(j), Fin.snoc evalPoint msbCoord)`
identically on `Fin (2 * 2 ^ m)`. -/
theorem eqHalfWeights_eqWeights_eq_eqPoly {K : Type*} [CommRing K] {m : ℕ}
    (evalPoint : Fin m → K) (msbCoord : K) (j : Fin (2 * 2 ^ m)) :
    eqHalfWeights (eqWeights evalPoint) msbCoord j =
      eqPoly (fun i : Fin (m + 1) => bitF (j.val.testBit i.val)) (Fin.snoc evalPoint msbCoord) := by
  have hsnoc : (fun i : Fin (m + 1) => bitF (F := K) (j.val.testBit i.val)) =
      Fin.snoc (fun i : Fin m => bitF (j.val.testBit i.val)) (bitF (j.val.testBit m)) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro k; simp
  rw [hsnoc, eqPoly_snoc]
  unfold eqHalfWeights eqWeights
  by_cases hlt : j.val < 2 ^ m
  · have hbm : j.val.testBit m = false := Nat.testBit_lt_two_pow hlt
    simp only [hlt, ↓reduceDIte, hbm, bitF_false]
    ring
  · have hge : 2 ^ m ≤ j.val := Nat.le_of_not_lt hlt
    have hj_eq : j.val = (j.val - 2 ^ m) + 2 ^ m := by omega
    have hbm : j.val.testBit m = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : j.val / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) j.isLt
      simp [hdiv]
    have hlow : ∀ i : Fin m, j.val.testBit i.val = (j.val - 2 ^ m).testBit i.val := fun i => by
      conv_lhs => rw [hj_eq]
      exact testBit_add_two_pow_lt i.isLt
    simp only [hlt, ↓reduceDIte, hbm, bitF_true]
    have heqP : eqPoly (fun i : Fin m => bitF (F := K) (j.val.testBit i.val)) evalPoint =
        eqPoly (fun i : Fin m => bitF (F := K) ((j.val - 2 ^ m).testBit i.val)) evalPoint := by
      congr 1; funext i; rw [hlow i]
    rw [heqP]
    ring

/-- Tensor factorization of `eqWeights` across `Fin.append zLo zHi`:
`eqWeights (Fin.append zLo zHi) (2^b * h + l) = eqWeights zLo l * eqWeights zHi h`. -/
theorem eqWeights_append {K : Type*} [CommRing K] {b t : ℕ}
    (zLo : Fin b → K) (zHi : Fin t → K) (l : Fin (2 ^ b)) (h : Fin (2 ^ t)) :
    eqWeights (Fin.append zLo zHi)
      ⟨2 ^ b * h.val + l.val, by
        rw [pow_add]
        have h1 : 2 ^ b * h.val + l.val < 2 ^ b * (h.val + 1) := by
          rw [mul_add, mul_one]; exact Nat.add_lt_add_left l.isLt _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h.isLt)⟩ =
      eqWeights zLo l * eqWeights zHi h := by
  unfold eqWeights eqPoly
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd, Fin.append_left, testBit_two_pow_mul_add_lt i.isLt]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hbit : (2 ^ b * h.val + l.val).testBit (b + j.val) = h.val.testBit j.val := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : (2 ^ b * h.val + l.val) / 2 ^ b = h.val := by
        rw [Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt l.isLt, add_zero]
      rw [hdiv]
    simp only [Fin.val_natAdd, Fin.append_right, hbit]

/-- `eqWeights zHi` at single-bit index `2 ^ i` equals `(∏ r, (1 - zHi r)) * (zHi i * (1 - zHi i)⁻¹)`
whenever `∀ r, zHi r ≠ 1`. -/
theorem eqWeights_two_pow {K : Type*} [Field K] {t : ℕ}
    (zHi : Fin t → K) (hne1 : ∀ r : Fin t, zHi r ≠ 1) (i : Fin t) :
    eqWeights zHi ⟨2 ^ i.val, Nat.pow_lt_pow_right (by decide) i.isLt⟩ =
      (∏ r : Fin t, (1 - zHi r)) * (zHi i * (1 - zHi i)⁻¹) := by
  unfold eqWeights eqPoly
  have hbit : ∀ r : Fin t, (2 ^ i.val).testBit r.val = decide (r = i) := by
    intro r
    rw [Nat.testBit_two_pow]
    by_cases hri : r = i
    · subst hri; simp
    · have hv : i.val ≠ r.val := fun h => hri (Fin.ext h.symm)
      simp [hri, hv]
  have hterm : ∀ r : Fin t,
      (1 - bitF (F := K) ((2 ^ i.val).testBit r.val)) * (1 - zHi r) +
        bitF ((2 ^ i.val).testBit r.val) * zHi r =
      if r = i then zHi r else 1 - zHi r := fun r => by
    rw [hbit r]
    by_cases hri : r = i <;> simp [hri]
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun r => 1 - zHi r) (Finset.mem_univ i)]
  have hne : 1 - zHi i ≠ 0 := sub_ne_zero.mpr (hne1 i).symm
  have hprod_eq :
      ∏ r ∈ Finset.univ.erase i, (if r = i then zHi r else 1 - zHi r) =
        ∏ r ∈ Finset.univ.erase i, (1 - zHi r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    simp [Finset.ne_of_mem_erase hr]
  rw [ite_eq_left rfl, hprod_eq]
  field_simp [hne]

/-- **Multilinear Schwartz–Zippel Lemma:** for any nonzero Boolean hypercube function
`f : (Fin b → Bool) → K`, the probability over uniform `z : Fin b → K` that `mleEval f z = 0`
is at most `b / |K|`. -/
theorem unifProb_mleEval_eq_zero_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ∀ {b : ℕ} (f : (Fin b → Bool) → K), (∃ x, f x ≠ 0) →
      unifProb (id : (Fin b → K) → (Fin b → K)) (fun z => mleEval f z = 0) ≤
        (b : ℝ) / (Fintype.card K : ℝ)
  | 0, f, ⟨x, hx⟩ => by
    classical
    unfold unifProb
    simp only [id_eq]
    have h0 : ∑ z : Fin 0 → K,
        @ite _ (mleEval f z = 0) (Classical.propDecidable _) (1 : ℝ) 0 = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      have hval : mleEval f z = f x := by
        unfold mleEval
        have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
          ext y; simp [funext_iff]
        rw [huniv, Finset.sum_singleton, eqPoly_zero, mul_one]
      rw [hval, ite_eq_right hx]
    rw [h0, zero_div]
    simp
  | b + 1, f, ⟨x, hx⟩ => by
    classical
    let e : K × (Fin b → K) ≃ (Fin (b + 1) → K) := Fin.consEquiv (fun _ : Fin (b + 1) => K)
    rw [unifProb_id_equiv e]
    let f₀ : (Fin b → Bool) → K := fun y => f (Fin.cons false y)
    let f₁ : (Fin b → Bool) → K := fun y => f (Fin.cons true y)
    let fd : (Fin b → Bool) → K := fun y => f₁ y - f₀ y
    have hsplit : ∀ (α : K) (z' : Fin b → K),
        mleEval f (e (α, z')) = mleEval f₀ z' + α * mleEval fd z' := by
      intro α z'
      change mleEval f (Fin.cons α z') = _
      rw [← mleEval_foldFirst]
      have hfeq : foldFirst α f = fun y => f₀ y + α * fd y := by
        funext y
        simp only [foldFirst, f₀, f₁, fd]
        ring
      rw [hfeq, mleEval_add, mleEval_smul]
    have hKpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
    have hZpos : (0 : ℝ) < Fintype.card (Fin b → K) := Nat.cast_pos.mpr Fintype.card_pos
    by_cases hfd : ∃ y, fd y ≠ 0
    · have hih := unifProb_mleEval_eq_zero_le fd hfd
      unfold unifProb at hih ⊢
      simp only [id_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at hih ⊢
      rw [Finset.sum_comm]
      have hinner : ∀ z' : Fin b → K,
          (∑ α : K, @ite _ (mleEval f (e (α, z')) = 0) (Classical.propDecidable _) (1 : ℝ) 0) ≤
            (Fintype.card K : ℝ) *
              (@ite _ (mleEval fd z' = 0) (Classical.propDecidable _) (1 : ℝ) 0) + 1 := by
        intro z'
        by_cases hdz : mleEval fd z' = 0
        · rw [ite_eq_left hdz, mul_one]
          calc ∑ α : K, @ite _ (mleEval f (e (α, z')) = 0) (Classical.propDecidable _) (1 : ℝ) 0
              ≤ ∑ _α : K, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (Fintype.card K : ℝ) := by simp
            _ ≤ (Fintype.card K : ℝ) + 1 := by linarith
        · rw [ite_eq_right hdz, mul_zero, zero_add]
          let α₀ : K := -mleEval f₀ z' * (mleEval fd z')⁻¹
          have huniq : ∀ α : K, mleEval f (e (α, z')) = 0 → α = α₀ := by
            intro α hα
            rw [hsplit] at hα
            have h1 : α * mleEval fd z' = -mleEval f₀ z' := eq_neg_of_add_eq_zero_right hα
            calc α = α * mleEval fd z' * (mleEval fd z')⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hdz, mul_one]
              _ = α₀ := by rw [h1]
          calc ∑ α : K, @ite _ (mleEval f (e (α, z')) = 0) (Classical.propDecidable _) (1 : ℝ) 0
              ≤ ∑ α : K, if α = α₀ then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun α _ => ?_
                by_cases hα : mleEval f (e (α, z')) = 0
                · rw [ite_eq_left hα, ite_eq_left (huniq α hα)]
                · rw [ite_eq_right hα]; split_ifs <;> norm_num
            _ = 1 := by simp
      calc (∑ z' : Fin b → K, ∑ α : K,
              @ite _ (mleEval f (e (α, z')) = 0) (Classical.propDecidable _) (1 : ℝ) 0) /
            ((Fintype.card K : ℝ) * (Fintype.card (Fin b → K) : ℝ))
          ≤ (∑ z' : Fin b → K,
              ((Fintype.card K : ℝ) *
                (@ite _ (mleEval fd z' = 0) (Classical.propDecidable _) (1 : ℝ) 0) + 1)) /
            ((Fintype.card K : ℝ) * (Fintype.card (Fin b → K) : ℝ)) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun z' _ => hinner z')
              (mul_nonneg hKpos.le hZpos.le)
        _ = (∑ z' : Fin b → K,
              @ite _ (mleEval fd z' = 0) (Classical.propDecidable _) (1 : ℝ) 0) /
              (Fintype.card (Fin b → K) : ℝ) +
            1 / (Fintype.card K : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one, add_div, mul_div_mul_left _ _ hKpos.ne']
            congr 1
            field_simp [hKpos.ne', hZpos.ne']
        _ ≤ (b : ℝ) / (Fintype.card K : ℝ) + 1 / (Fintype.card K : ℝ) :=
            add_le_add hih le_rfl
        _ = ((b + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
            rw [← add_div]; push_cast; rfl
    · push Not at hfd
      have hf0 : ∃ y, f₀ y ≠ 0 := by
        refine ⟨fun j => x j.succ, ?_⟩
        have hx' : x = Fin.cons (x 0) (fun j => x j.succ) := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        cases h0 : x 0 with
        | false =>
          rw [hx', h0] at hx
          exact hx
        | true =>
          rw [hx', h0] at hx
          have heq0 : f₁ (fun j => x j.succ) = f₀ (fun j => x j.succ) :=
            sub_eq_zero.mp (hfd (fun j => x j.succ))
          exact heq0 ▸ hx
      have hfd0 : ∀ z' : Fin b → K, mleEval fd z' = 0 := fun z' => by
        have : fd = fun _ => 0 := funext hfd
        rw [this, mleEval_zero]
      have heq_f0 : (fun p : K × (Fin b → K) => mleEval f (e p) = 0) =
          (fun p : K × (Fin b → K) => mleEval f₀ p.2 = 0) := by
        funext ⟨α, z'⟩
        simp [hsplit, hfd0 z']
      rw [heq_f0, unifProb_id_prod_snd (E := fun z' : Fin b → K => mleEval f₀ z' = 0)]
      refine (unifProb_mleEval_eq_zero_le f₀ hf0).trans ?_
      refine div_le_div_of_nonneg_right ?_ hKpos.le
      exact_mod_cast Nat.le_succ b

/-- Base-field vanishing polynomial `Z(X) = ∏ r : Fin k₀, (X - C (xs r))` of degree `k₀`. -/
noncomputable def xsVanishingPoly {K₀ : Type*} [Field K₀] {k₀ : ℕ} (xs : Fin k₀ → K₀) : K₀[X] :=
  ∏ r : Fin k₀, (X - C (xs r))

theorem xsVanishingPoly_monic {K₀ : Type*} [Field K₀] {k₀ : ℕ} (xs : Fin k₀ → K₀) :
    (xsVanishingPoly xs).Monic :=
  monic_prod_of_monic _ _ fun r _ => monic_X_sub_C (xs r)

theorem xsVanishingPoly_natDegree {K₀ : Type*} [Field K₀] {k₀ : ℕ} (xs : Fin k₀ → K₀) :
    (xsVanishingPoly xs).natDegree = k₀ := by
  unfold xsVanishingPoly
  rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C (xs r)]
  simp

theorem xsVanishingPoly_coeff_top {K₀ : Type*} [Field K₀] {k₀ : ℕ} (xs : Fin k₀ → K₀) :
    (xsVanishingPoly xs).coeff k₀ = 1 := by
  have h := (xsVanishingPoly_monic xs).leadingCoeff
  rw [Polynomial.leadingCoeff, xsVanishingPoly_natDegree] at h
  exact h

theorem xsVanishingPoly_eval_eq_zero {K₀ : Type*} [Field K₀] {k₀ : ℕ}
    (xs : Fin k₀ → K₀) (i : Fin k₀) :
    (xsVanishingPoly xs).eval (xs i) = 0 := by
  unfold xsVanishingPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Low-block multilinear scalar `c_Z(zLo) = ∑_{u ≤ k₀} eq_lo(u) * ι(Z.coeff u)`. -/
noncomputable def vanishingBlockScalar {K₀ K : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {b k₀ : ℕ} (hk₀b : k₀ < 2 ^ b) (xs : Fin k₀ → K₀)
    (zLo : Fin b → K) : K :=
  ∑ u : Fin (k₀ + 1), eqWeights zLo ⟨u.val, by omega⟩ * ι ((xsVanishingPoly xs).coeff u.val)

/-- `vanishingBlockScalar` vanishes on at most a `b / |K|` fraction of `zLo : Fin b → K`. -/
theorem unifProb_vanishingBlockScalar_eq_zero_le
    {K₀ K : Type*} [Field K₀] [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {b k₀ : ℕ} (hk₀b : k₀ < 2 ^ b) (xs : Fin k₀ → K₀) :
    unifProb (id : (Fin b → K) → (Fin b → K))
      (fun zLo => vanishingBlockScalar ι hk₀b xs zLo = 0) ≤
      (b : ℝ) / (Fintype.card K : ℝ) := by
  let fZ : (Fin b → Bool) → K := fun bits =>
    if natOfBits bits ≤ k₀ then ι ((xsVanishingPoly xs).coeff (natOfBits bits)) else 0
  have hfZ_nz : ∃ bits, fZ bits ≠ 0 := by
    refine ⟨(bitsEquivFin b).symm ⟨k₀, hk₀b⟩, ?_⟩
    have hnat : natOfBits ((bitsEquivFin b).symm ⟨k₀, hk₀b⟩) = k₀ :=
      congrArg Fin.val ((bitsEquivFin b).apply_symm_apply ⟨k₀, hk₀b⟩)
    simp only [fZ, hnat, le_refl, ↓reduceIte, xsVanishingPoly_coeff_top, map_one, ne_eq,
      one_ne_zero, not_false_eq_true]
  have hmle_eq : ∀ zLo : Fin b → K, mleEval fZ zLo = vanishingBlockScalar ι hk₀b xs zLo := by
    intro zLo
    unfold mleEval vanishingBlockScalar
    rw [← Equiv.sum_comp (bitsEquivFin b).symm]
    have hterm : ∀ a : Fin (2 ^ b),
        fZ ((bitsEquivFin b).symm a) *
            eqPoly (fun i => bitF (((bitsEquivFin b).symm a) i)) zLo =
          if a.val < k₀ + 1 then
            eqWeights zLo a * ι ((xsVanishingPoly xs).coeff a.val)
          else 0 := by
      intro a
      have hnat : natOfBits ((bitsEquivFin b).symm a) = a.val :=
        congrArg Fin.val ((bitsEquivFin b).apply_symm_apply a)
      dsimp only [fZ]
      rw [hnat]
      by_cases hlt : a.val < k₀ + 1
      · have hle : a.val ≤ k₀ := by omega
        rw [ite_eq_left hle, ite_eq_left hlt]
        change ι ((xsVanishingPoly xs).coeff a.val) * eqWeights zLo a = _
        ring
      · have hle : ¬ (a.val ≤ k₀) := by omega
        rw [ite_eq_right hle, ite_eq_right hlt, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun u _ => (⟨u.val, by omega⟩ : Fin (2 ^ b))) ?_ ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact u.isLt
    · intro u₁ _ u₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (2 ^ b) → ℕ) h)
    · intro a ha
      have hlt : a.val < k₀ + 1 := (Finset.mem_filter.mp ha).2
      exact ⟨⟨a.val, hlt⟩, Finset.mem_univ _, rfl⟩
    · intro u _; rfl
  have hEq : (fun zLo : Fin b → K => vanishingBlockScalar ι hk₀b xs zLo = 0) =
      (fun zLo : Fin b → K => mleEval fZ zLo = 0) := by
    funext zLo; rw [hmle_eq zLo]
  rw [hEq]
  exact unifProb_mleEval_eq_zero_le fZ hfZ_nz

/-- The `t` Möbius-transformed high coordinates `zHi i * (1 - zHi i)⁻¹` span `K` over `K₀`. -/
def MobiusSpanTop {K₀ K : Type*} [Field K₀] [Field K] (ι : K₀ →+* K) {t : ℕ}
    (zHi : Fin t → K) : Prop :=
  letI : Algebra K₀ K := ι.toAlgebra
  Submodule.span K₀ (Set.range fun i : Fin t => zHi i * (1 - zHi i)⁻¹) = ⊤

/-- **Deterministic Vanishing-Polynomial Sufficiency (`suffixKerSurj_of_good_evalPoint`):**
If `S ≤ 2 ^ b`, `k₀ < 2 ^ b`, `vanishingBlockScalar ι hk₀b xs zLo ≠ 0`, `∀ i, zHi i ≠ 1`,
and `MobiusSpanTop ι zHi` (the `t` Möbius-transformed coordinates `u_i = zHi i * (1 - zHi i)⁻¹`
span `K` over `K₀`), then `SuffixKerSurj` (`A_eq(ker(A_coset)) = K`) holds for
`eqWeights (Fin.append zLo zHi)`! -/
theorem suffixKerSurj_of_good_evalPoint
    {K₀ K : Type*} [Field K₀] [Field K]
    (ι : K₀ →+* K) {b t S k₀ : ℕ}
    (hSb : S ≤ 2 ^ b) (hk₀b : k₀ < 2 ^ b)
    (xs : Fin k₀ → K₀) (zLo : Fin b → K) (zHi : Fin t → K)
    (hcZ : vanishingBlockScalar ι hk₀b xs zLo ≠ 0)
    (hne1 : ∀ i : Fin t, zHi i ≠ 1)
    (hspan : MobiusSpanTop ι zHi) :
    SuffixKerSurj ι
      (le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t)))
      xs (eqWeights (Fin.append zLo zHi)) := by
  let _ : Algebra K₀ K := ι.toAlgebra
  unfold MobiusSpanTop at hspan
  have hSN : S ≤ 2 ^ (b + t) :=
    le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
  -- For each `i : Fin t`, place `Z(X)` in high block `2 ^ i` at indices `2^b * 2^i + u`.
  let offOf : Fin t → ℕ := fun i => 2 ^ b * 2 ^ i.val - S
  have hoff_ge : ∀ i : Fin t, S ≤ 2 ^ b * 2 ^ i.val := fun i =>
    le_trans hSb (Nat.le_mul_of_pos_right (2 ^ b) (Nat.two_pow_pos i.val))
  have hoff_hi : ∀ (i : Fin t) (u : Fin (k₀ + 1)),
      offOf i + u.val < 2 ^ (b + t) - S := by
    intro i u
    have hpow_i : 2 ^ i.val + 1 ≤ 2 ^ t := by
      have hlt : 2 ^ i.val < 2 ^ t := Nat.pow_lt_pow_right (by decide) i.isLt
      omega
    have hpos_lt : 2 ^ b * 2 ^ i.val + u.val < 2 ^ (b + t) := by
      rw [pow_add]
      have h1 : 2 ^ b * 2 ^ i.val + u.val < 2 ^ b * (2 ^ i.val + 1) := by
        rw [mul_add, mul_one]; exact Nat.add_lt_add_left (by omega : u.val < 2 ^ b) _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hpow_i)
    have hge := hoff_ge i
    dsimp only [offOf]
    omega
  let vOf : Fin t → Fin (2 ^ (b + t) - S) → K₀ := fun i j =>
    if h1 : offOf i ≤ j.val then
      if h2 : j.val - offOf i < k₀ + 1 then
        (xsVanishingPoly xs).coeff (j.val - offOf i)
      else 0
    else 0
  -- (1) Every `vOf i` vanishes at all `k₀` Round-0 coset points `xs`.
  have hv_ker : ∀ (i : Fin t) (r : Fin k₀), (polyOfFin (vOf i)).eval (xs r) = 0 := by
    intro i r
    rw [eval_polyOfFin]
    have hsum : ∑ j : Fin (2 ^ (b + t) - S), vOf i j * (xs r) ^ j.val =
        ∑ u : Fin (k₀ + 1), (xsVanishingPoly xs).coeff u.val * (xs r) ^ (offOf i + u.val) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin (2 ^ (b + t) - S) =>
          offOf i ≤ j.val ∧ j.val - offOf i < k₀ + 1) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun j hj =>
            (⟨j.val - offOf i, (Finset.mem_filter.mp hj).2.2⟩ : Fin (k₀ + 1)))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := (Finset.mem_filter.mp hj₁).2.1
          have h2 := (Finset.mem_filter.mp hj₂).2.1
          have hv : j₁.val - offOf i = j₂.val - offOf i :=
            congrArg (Fin.val : Fin (k₀ + 1) → ℕ) hEq
          exact Fin.ext (by omega)
        · intro u _
          refine ⟨⟨offOf i + u.val, hoff_hi i u⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Nat.le_add_right _ _, by have := u.isLt; omega⟩
          · ext; simp
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2.1
          have h2 := (Finset.mem_filter.mp hj).2.2
          have hadd : offOf i + (j.val - offOf i) = j.val := by omega
          simp only [vOf, h1, h2, ↓reduceDIte, hadd]
      · intro j _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        dsimp only [vOf]
        split_ifs with h1 h2
        · exact absurd h2 (hnot h1)
        · ring
        · ring
    rw [hsum]
    have hfac : ∑ u : Fin (k₀ + 1),
          (xsVanishingPoly xs).coeff u.val * (xs r) ^ (offOf i + u.val) =
        (xs r) ^ (offOf i) * (polyOfFin (fun u : Fin (k₀ + 1) =>
          (xsVanishingPoly xs).coeff u.val)).eval (xs r) := by
      rw [eval_polyOfFin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [pow_add]; ring
    have hdeg : (xsVanishingPoly xs).degree < ((k₀ + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (xsVanishingPoly_monic xs).ne_zero, xsVanishingPoly_natDegree]
      exact_mod_cast Nat.lt_succ_self k₀
    rw [hfac, polyOfFin_coeff_eq hdeg, xsVanishingPoly_eval_eq_zero xs r, mul_zero]
  -- (2) Compute `A_eq(vOf i) = α * u_i` where `α = (∏ (1 - zHi r)) * c_Z(zLo) ≠ 0`.
  let eqHi0 : K := ∏ r : Fin t, (1 - zHi r)
  let α : K := eqHi0 * vanishingBlockScalar ι hk₀b xs zLo
  have heqHi0_nz : eqHi0 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => sub_ne_zero.mpr (hne1 r).symm
  have hα_nz : α ≠ 0 := mul_ne_zero heqHi0_nz hcZ
  have hv_eval : ∀ i : Fin t,
      (∑ j : Fin (2 ^ (b + t) - S),
          eqWeights (Fin.append zLo zHi) ⟨S + j.val, by omega⟩ * ι (vOf i j)) =
        α * (zHi i * (1 - zHi i)⁻¹) := by
    intro i
    have hsum : ∑ j : Fin (2 ^ (b + t) - S),
          eqWeights (Fin.append zLo zHi) ⟨S + j.val, by omega⟩ * ι (vOf i j) =
        ∑ u : Fin (k₀ + 1),
          eqWeights (Fin.append zLo zHi) ⟨S + (offOf i + u.val), by
            have := hoff_hi i u; omega⟩ * ι ((xsVanishingPoly xs).coeff u.val) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin (2 ^ (b + t) - S) =>
          offOf i ≤ j.val ∧ j.val - offOf i < k₀ + 1) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun j hj =>
            (⟨j.val - offOf i, (Finset.mem_filter.mp hj).2.2⟩ : Fin (k₀ + 1)))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := (Finset.mem_filter.mp hj₁).2.1
          have h2 := (Finset.mem_filter.mp hj₂).2.1
          have hv : j₁.val - offOf i = j₂.val - offOf i :=
            congrArg (Fin.val : Fin (k₀ + 1) → ℕ) hEq
          exact Fin.ext (by omega)
        · intro u _
          refine ⟨⟨offOf i + u.val, hoff_hi i u⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Nat.le_add_right _ _, by have := u.isLt; omega⟩
          · ext; simp
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2.1
          have h2 := (Finset.mem_filter.mp hj).2.2
          have hfin : (⟨S + j.val, by omega⟩ : Fin (2 ^ (b + t))) =
              ⟨S + (offOf i + (j.val - offOf i)), by
                have := hoff_hi i ⟨j.val - offOf i, h2⟩; omega⟩ := by
            apply Fin.ext; dsimp only; omega
          simp only [vOf, h1, h2, ↓reduceDIte]
          rw [hfin]
      · intro j _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        dsimp only [vOf]
        split_ifs with h1 h2
        · exact absurd h2 (hnot h1)
        · simp
        · simp
    rw [hsum]
    have hidx : ∀ u : Fin (k₀ + 1),
        (⟨S + (offOf i + u.val), by have := hoff_hi i u; omega⟩ : Fin (2 ^ (b + t))) =
          ⟨2 ^ b * (2 ^ i.val) + u.val, by
            have h1 := hoff_hi i u
            have hge := hoff_ge i
            dsimp only [offOf] at h1
            omega⟩ := by
      intro u
      have hge := hoff_ge i
      apply Fin.ext; dsimp only [offOf]; omega
    have hfac : ∀ u : Fin (k₀ + 1),
        eqWeights (Fin.append zLo zHi) ⟨S + (offOf i + u.val), by
            have := hoff_hi i u; omega⟩ * ι ((xsVanishingPoly xs).coeff u.val) =
          (eqHi0 * (zHi i * (1 - zHi i)⁻¹)) *
            (eqWeights zLo ⟨u.val, by omega⟩ * ι ((xsVanishingPoly xs).coeff u.val)) := by
      intro u
      rw [hidx u]
      have hsplit := eqWeights_append zLo zHi ⟨u.val, by omega⟩
        ⟨2 ^ i.val, Nat.pow_lt_pow_right (by decide) i.isLt⟩
      rw [hsplit, eqWeights_two_pow zHi hne1 i]
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    dsimp only [α, vanishingBlockScalar]
    ring
  -- (3) Combine `vOf i` using `K₀`-span of `{zHi i * (1 - zHi i)⁻¹}`.
  intro y
  have hmem : α⁻¹ * y ∈ Submodule.span K₀ (Set.range fun i : Fin t => zHi i * (1 - zHi i)⁻¹) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun K₀).mp hmem
  refine ⟨fun j => ∑ i : Fin t, coeff i * vOf i j, ?_, ?_⟩
  · intro r
    rw [eval_polyOfFin]
    have hsw : ∑ j : Fin (2 ^ (b + t) - S), (∑ i : Fin t, coeff i * vOf i j) * (xs r) ^ j.val =
        ∑ i : Fin t, coeff i * (polyOfFin (vOf i)).eval (xs r) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_polyOfFin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsw]
    exact Finset.sum_eq_zero fun i _ => by rw [hv_ker i r, mul_zero]
  · have hsw : ∑ j : Fin (2 ^ (b + t) - S),
          eqWeights (Fin.append zLo zHi) ⟨S + j.val, by omega⟩ *
            ι (∑ i : Fin t, coeff i * vOf i j) =
        ∑ i : Fin t, ι (coeff i) * (∑ j : Fin (2 ^ (b + t) - S),
          eqWeights (Fin.append zLo zHi) ⟨S + j.val, by omega⟩ * ι (vOf i j)) := by
      simp_rw [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsw]
    simp_rw [hv_eval]
    have hlin : ∑ i : Fin t, ι (coeff i) * (α * (zHi i * (1 - zHi i)⁻¹)) =
        α * ∑ i : Fin t, coeff i • (zHi i * (1 - zHi i)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ι (coeff i) * (α * (zHi i * (1 - zHi i)⁻¹)) =
        α * (ι (coeff i) * (zHi i * (1 - zHi i)⁻¹))
      ring
    rw [hlin, hcoeff, ← mul_assoc, mul_inv_cancel₀ hα_nz, one_mul]

/-- Every proper `K₀`-submodule of `K` is contained in `LinearMap.ker φ` for some nonzero
`K₀`-linear functional `φ : K →ₗ[K₀] K₀`. -/
private theorem exists_nonzero_dual_vanishing
    {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    (V : Submodule K₀ K) (hV : V ≠ ⊤) :
    ∃ φ : K →ₗ[K₀] K₀, φ ≠ 0 ∧ ∀ v ∈ V, φ v = 0 := by
  have hy_ex : ∃ y : K, y ∉ V := by
    by_contra hall
    push Not at hall
    exact hV (eq_top_iff.mpr fun y _ => hall y)
  obtain ⟨y, hy⟩ := hy_ex
  let B := Module.Basis.ofVectorSpace K₀ (K ⧸ V)
  have hqy_nz : Submodule.Quotient.mk (p := V) y ≠ 0 := by
    intro h0
    exact hy ((Submodule.Quotient.mk_eq_zero V).mp h0)
  have hidx_ex : ∃ idx, B.repr (Submodule.Quotient.mk (p := V) y) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrep0 : B.repr (Submodule.Quotient.mk (p := V) y) = 0 := Finsupp.ext hall
    exact hqy_nz (B.repr.injective (hrep0.trans (map_zero B.repr).symm))
  obtain ⟨idx, hidx⟩ := hidx_ex
  refine ⟨(B.coord idx).comp (Submodule.mkQ V), ?_, ?_⟩
  · intro h0
    have hval := LinearMap.congr_fun h0 y
    exact hidx hval
  · intro v hv
    simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv]

/-- Cardinality of `LinearMap.ker φ` for any nonzero `K₀`-linear functional `φ : K →ₗ[K₀] K₀`
equals `|K₀| ^ (d - 1)`. -/
private theorem card_ker_dual_eq
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K] [Algebra K₀ K]
    {d : ℕ} (hd : Module.finrank K₀ K = d)
    (φ : K →ₗ[K₀] K₀) [Fintype (LinearMap.ker φ)] (hφ : φ ≠ 0) :
    Fintype.card (LinearMap.ker φ) = (Fintype.card K₀) ^ (d - 1) := by
  have hrange : LinearMap.range φ = ⊤ := by
    have hex : ∃ x : K, φ x ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
    obtain ⟨x, hx⟩ := hex
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (φ x)⁻¹) • x, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, hd] at hrk
  have hker_dim : Module.finrank K₀ (LinearMap.ker φ) = d - 1 := by omega
  have hcard := Module.card_eq_pow_finrank (K := K₀) (V := LinearMap.ker φ)
  rw [hker_dim] at hcard
  exact_mod_cast hcard

/-- For any fixed nonzero `K₀`-linear functional `φ : K →ₗ[K₀] K₀`, at most `|K₀| ^ (d - 1)`
elements `z ∈ K` satisfy `z ≠ 1 ∧ φ (z * (1 - z)⁻¹) = 0`. -/
private theorem card_mobius_in_ker_le
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K] [Algebra K₀ K]
    {d : ℕ} (hd : Module.finrank K₀ K = d)
    (φ : K →ₗ[K₀] K₀) (hφ : φ ≠ 0) :
    (Finset.univ.filter fun z : K => z ≠ 1 ∧ φ (z * (1 - z)⁻¹) = 0).card ≤
      (Fintype.card K₀) ^ (d - 1) := by
  let _ : Fintype (LinearMap.ker φ) := Fintype.ofFinite (LinearMap.ker φ)
  let S := Finset.univ.filter fun z : K => z ≠ 1 ∧ φ (z * (1 - z)⁻¹) = 0
  let f : {z : K // z ∈ S} → LinearMap.ker φ :=
    fun ⟨z, hz⟩ => ⟨z * (1 - z)⁻¹, (Finset.mem_filter.mp hz).2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    have h1 : 1 - z₁ ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hz₁).2.1.symm
    have h2 : 1 - z₂ ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hz₂).2.1.symm
    have hval : z₁ * (1 - z₁)⁻¹ = z₂ * (1 - z₂)⁻¹ := congrArg Subtype.val heq
    have hcross : z₁ * (1 - z₂) = z₂ * (1 - z₁) := by
      have hm := congrArg (fun x => x * ((1 - z₁) * (1 - z₂))) hval
      have hl : z₁ * (1 - z₁)⁻¹ * ((1 - z₁) * (1 - z₂)) = z₁ * (1 - z₂) := by
        rw [← mul_assoc, mul_assoc z₁, inv_mul_cancel₀ h1, mul_one]
      have hr : z₂ * (1 - z₂)⁻¹ * ((1 - z₁) * (1 - z₂)) = z₂ * (1 - z₁) := by
        rw [mul_comm (1 - z₁) (1 - z₂), ← mul_assoc, mul_assoc z₂, inv_mul_cancel₀ h2, mul_one]
      rw [hl, hr] at hm
      exact hm
    have hz : z₁ = z₂ := by linear_combination hcross
    exact Subtype.ext hz
  calc S.card = Fintype.card {z : K // z ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (LinearMap.ker φ) := Fintype.card_le_of_injective f hf_inj
    _ = (Fintype.card K₀) ^ (d - 1) := card_ker_dual_eq hd φ hφ

/-- **`K₀`-Hyperplane Double-Counting Bound (`unifProb_mobius_span_ne_top_le`):**
For uniform `zHi : Fin t → K` over a degree-`d` extension `K / K₀` (`|K| = q^d`), the probability
that `∀ i, zHi i ≠ 1` AND `{zHi i * (1 - zHi i)⁻¹ | i : Fin t}` fails to span `K` over `K₀`
is at most `(∑ j : Fin d, q ^ j) * (q ^ (d - 1) / q ^ d) ^ t`. -/
theorem unifProb_mobius_span_ne_top_le
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {d t : ℕ} (hcard : Fintype.card K = (Fintype.card K₀) ^ d) :
    unifProb (id : (Fin t → K) → (Fin t → K))
      (fun zHi => (∀ i : Fin t, zHi i ≠ 1) ∧ ¬ MobiusSpanTop ι zHi) ≤
      (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
        ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t := by
  classical
  let _ : Algebra K₀ K := ι.toAlgebra
  have _ : Finite (K →ₗ[K₀] K₀) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (K →ₗ[K₀] K₀) := Fintype.ofFinite (K →ₗ[K₀] K₀)
  have hq2 : 2 ≤ Fintype.card K₀ := Fintype.one_lt_card
  have hq_gt1 : 1 < Fintype.card K₀ := by omega
  have hdim_card : Fintype.card K = (Fintype.card K₀) ^ (Module.finrank K₀ K) := by
    exact_mod_cast Module.card_eq_pow_finrank (K := K₀) (V := K)
  have hd : Module.finrank K₀ K = d :=
    Nat.pow_right_injective hq_gt1 (hdim_card.symm.trans hcard)
  let DualNZ := Finset.univ.filter fun φ : K →ₗ[K₀] K₀ => φ ≠ 0
  let Bad := Finset.univ.filter fun zHi : Fin t → K =>
    (∀ i : Fin t, zHi i ≠ 1) ∧ ¬ MobiusSpanTop ι zHi
  -- (1) Every bad `zHi` is annihilated by at least `|K₀| - 1` nonzero functionals `φ ∈ DualNZ`.
  have hpoint : ∀ zHi ∈ Bad,
      Fintype.card K₀ - 1 ≤
        (DualNZ.filter fun φ => ∀ i : Fin t, φ (zHi i * (1 - zHi i)⁻¹) = 0).card := by
    intro zHi hzHi
    have hneTop : Submodule.span K₀ (Set.range fun i : Fin t => zHi i * (1 - zHi i)⁻¹) ≠ ⊤ :=
      (Finset.mem_filter.mp hzHi).2.2
    obtain ⟨φ₀, hφ₀_nz, hφ₀_van⟩ := exists_nonzero_dual_vanishing _ hneTop
    have hx₀_ex : ∃ x₀ : K, φ₀ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ₀_nz (LinearMap.ext hall)
    obtain ⟨x₀, hx₀⟩ := hx₀_ex
    let K₀NZ := Finset.univ.filter fun c : K₀ => c ≠ 0
    have hcard_K0NZ : K₀NZ.card = Fintype.card K₀ - 1 := by
      have : K₀NZ = Finset.univ.erase (0 : K₀) := by ext c; simp [K₀NZ]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← hcard_K0NZ]
    refine Finset.card_le_card_of_injOn (fun c : K₀ => c • φ₀) ?_ ?_
    · intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro h0
        have := LinearMap.congr_fun h0 x₀
        simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
        exact mul_ne_zero hc0 hx₀ this
      · intro i
        have hmem : zHi i * (1 - zHi i)⁻¹ ∈
            Submodule.span K₀ (Set.range fun j : Fin t => zHi j * (1 - zHi j)⁻¹) :=
          Submodule.subset_span ⟨i, rfl⟩
        simp [hφ₀_van _ hmem]
    · intro c₁ _ c₂ _ heq
      have := LinearMap.congr_fun heq x₀
      simp only [LinearMap.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hx₀ this
  -- (2) Double-count pairs `(zHi, φ)` with `zHi ∈ Bad`, `φ ∈ DualNZ`, `∀ i, φ (u_i) = 0`.
  have hdouble :
      (Fintype.card K₀ - 1) * Bad.card ≤ DualNZ.card * ((Fintype.card K₀) ^ (d - 1)) ^ t := by
    calc (Fintype.card K₀ - 1) * Bad.card
        = ∑ _zHi ∈ Bad, (Fintype.card K₀ - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ zHi ∈ Bad,
            (DualNZ.filter fun φ => ∀ i : Fin t, φ (zHi i * (1 - zHi i)⁻¹) = 0).card :=
          Finset.sum_le_sum hpoint
      _ = ∑ zHi ∈ Bad, ∑ φ ∈ DualNZ,
            if ∀ i : Fin t, φ (zHi i * (1 - zHi i)⁻¹) = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun zHi _ => by rw [Finset.card_filter]
      _ = ∑ φ ∈ DualNZ, ∑ zHi ∈ Bad,
            if ∀ i : Fin t, φ (zHi i * (1 - zHi i)⁻¹) = 0 then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ φ ∈ DualNZ,
            (Finset.univ.filter fun zHi : Fin t → K =>
              ∀ i : Fin t, zHi i ≠ 1 ∧ φ (zHi i * (1 - zHi i)⁻¹) = 0).card := by
          refine Finset.sum_le_sum fun φ _ => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_card fun zHi hz => ?_
          have h1 := (Finset.mem_filter.mp hz).1
          have h2 := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => ⟨(Finset.mem_filter.mp h1).2.1 i, h2 i⟩⟩
      _ ≤ ∑ _φ ∈ DualNZ, ((Fintype.card K₀) ^ (d - 1)) ^ t := by
          refine Finset.sum_le_sum fun φ hφ => ?_
          have hφ_nz : φ ≠ 0 := (Finset.mem_filter.mp hφ).2
          have hpi :
              (Finset.univ.filter fun zHi : Fin t → K =>
                ∀ i : Fin t, zHi i ≠ 1 ∧ φ (zHi i * (1 - zHi i)⁻¹) = 0) =
              Fintype.piFinset (fun _ : Fin t =>
                Finset.univ.filter fun z : K => z ≠ 1 ∧ φ (z * (1 - z)⁻¹) = 0) := by
            ext zHi; simp [Fintype.mem_piFinset]
          rw [hpi, Fintype.card_piFinset]
          calc ∏ _i : Fin t,
                (Finset.univ.filter fun z : K => z ≠ 1 ∧ φ (z * (1 - z)⁻¹) = 0).card
              ≤ ∏ _i : Fin t, (Fintype.card K₀) ^ (d - 1) :=
                Finset.prod_le_prod fun _ _ => card_mobius_in_ker_le hd φ hφ_nz
            _ = ((Fintype.card K₀) ^ (d - 1)) ^ t := by simp
      _ = DualNZ.card * ((Fintype.card K₀) ^ (d - 1)) ^ t := by
          rw [Finset.sum_const, smul_eq_mul]
  -- (3) Compute `DualNZ.card = |K₀|^d - 1 = (|K₀| - 1) * ∑_{j < d} |K₀|^j`.
  have hdual_card : DualNZ.card = (Fintype.card K₀) ^ d - 1 := by
    have hfin : Module.finrank K₀ (K →ₗ[K₀] K₀) = d := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one, hd]
    have hfull : Fintype.card (K →ₗ[K₀] K₀) = (Fintype.card K₀) ^ d := by
      have hc := Module.card_eq_pow_finrank (K := K₀) (V := K →ₗ[K₀] K₀)
      rw [hfin] at hc
      exact_mod_cast hc
    have hErase : DualNZ = Finset.univ.erase (0 : K →ₗ[K₀] K₀) := by ext φ; simp [DualNZ]
    rw [hErase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfull]
  have hgeom : (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) * ((Fintype.card K₀ : ℝ) - 1) =
      (Fintype.card K₀ : ℝ) ^ d - 1 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul (Fintype.card K₀ : ℝ) d
  have hq1_pos : (0 : ℝ) < (Fintype.card K₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card K₀ : ℝ) := by exact_mod_cast hq2
    linarith
  have hdouble_real :
      ((Fintype.card K₀ : ℝ) - 1) * (Bad.card : ℝ) ≤
        ((Fintype.card K₀ : ℝ) ^ d - 1) * (((Fintype.card K₀ : ℝ) ^ (d - 1)) ^ t) := by
    have h1 : ((Fintype.card K₀ - 1 : ℕ) : ℝ) = (Fintype.card K₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : ((DualNZ.card : ℕ) : ℝ) = (Fintype.card K₀ : ℝ) ^ d - 1 := by
      rw [hdual_card, Nat.cast_sub (Nat.one_le_pow d _ (by omega)), Nat.cast_pow, Nat.cast_one]
    have hcast : ((Fintype.card K₀ - 1 : ℕ) : ℝ) * (Bad.card : ℝ) ≤
        (DualNZ.card : ℝ) * ((((Fintype.card K₀) ^ (d - 1)) ^ t : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    rw [h1, h2] at hcast
    simpa [Nat.cast_pow] using hcast
  rw [← hgeom] at hdouble_real
  have hbad_le :
      (Bad.card : ℝ) ≤
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          (((Fintype.card K₀ : ℝ) ^ (d - 1)) ^ t) := by
    have hrearr : ((Fintype.card K₀ : ℝ) - 1) * (Bad.card : ℝ) ≤
        ((Fintype.card K₀ : ℝ) - 1) *
          ((∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
            (((Fintype.card K₀ : ℝ) ^ (d - 1)) ^ t)) := by
      linarith
    exact le_of_mul_le_mul_left hrearr hq1_pos
  rw [unifProb_eq_card_div]
  have hcard_fun : (Fintype.card (Fin t → K) : ℝ) = (Fintype.card K : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcard_fun]
  have hKt_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ t :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) t
  calc (Bad.card : ℝ) / (Fintype.card K : ℝ) ^ t
      ≤ ((∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
            (((Fintype.card K₀ : ℝ) ^ (d - 1)) ^ t)) / (Fintype.card K : ℝ) ^ t :=
        div_le_div_of_nonneg_right hbad_le hKt_pos.le
    _ = (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t := by
        rw [div_pow, mul_div_assoc]

/-- Union bound: `Pr_{zHi ∈ K^t}[∃ i, zHi i = 1] ≤ t / |K|`. -/
theorem unifProb_exists_eq_one_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] (t : ℕ) :
    unifProb (id : (Fin t → K) → (Fin t → K)) (fun zHi => ∃ i : Fin t, zHi i = 1) ≤
      (t : ℝ) / (Fintype.card K : ℝ) := by
  classical
  unfold unifProb
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin t → K) := Nat.cast_pos.mpr Fintype.card_pos
  have hstep :
      (∑ zHi : Fin t → K, @ite _ (∃ i : Fin t, zHi i = 1) (Classical.propDecidable _) (1 : ℝ) 0) ≤
        ∑ i : Fin t, ∑ zHi : Fin t → K, if zHi i = 1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun zHi _ => ?_
    by_cases hex : ∃ i : Fin t, zHi i = 1
    · rw [ite_eq_left hex]
      obtain ⟨i₀, hi₀⟩ := hex
      have hle := Finset.single_le_sum
        (f := fun i : Fin t => if zHi i = 1 then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
      simpa [hi₀] using hle
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsingle : ∀ i : Fin t,
      (∑ zHi : Fin t → K, if zHi i = 1 then (1 : ℝ) else 0) /
        (Fintype.card (Fin t → K) : ℝ) = 1 / (Fintype.card K : ℝ) := by
    intro i
    have h := isUniformPushforward_proj_fin_univ (m := t) (α := K) i (1 : K)
    unfold unifMass at h
    convert h using 2
    refine Finset.sum_congr rfl fun zHi _ => by by_cases heq : zHi i = 1 <;> simp [heq]
  calc (∑ zHi : Fin t → K, @ite _ (∃ i : Fin t, zHi i = 1) (Classical.propDecidable _) (1 : ℝ) 0) /
        (Fintype.card (Fin t → K) : ℝ)
      ≤ (∑ i : Fin t, ∑ zHi : Fin t → K, if zHi i = 1 then (1 : ℝ) else 0) /
          (Fintype.card (Fin t → K) : ℝ) :=
        div_le_div_of_nonneg_right hstep hcard_pos.le
    _ = ∑ i : Fin t, (∑ zHi : Fin t → K, if zHi i = 1 then (1 : ℝ) else 0) /
          (Fintype.card (Fin t → K) : ℝ) := Finset.sum_div _ _ _
    _ = ∑ _i : Fin t, (1 / (Fintype.card K : ℝ)) := Finset.sum_congr rfl fun i _ => hsingle i
    _ = (t : ℝ) / (Fintype.card K : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]

/-- Bijection `(Fin b → α) × (Fin t → α) ≃ (Fin (b + t) → α)` via `Fin.append`. -/
def finAppendEquiv {α : Type*} (b t : ℕ) :
    (Fin b → α) × (Fin t → α) ≃ (Fin (b + t) → α) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd t i), fun j => z (Fin.natAdd b j))
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv z := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]

/-- **General Random-`evalPoint` Bad-Event Bound (`unifProb_not_suffixKerSurj_le`):**
For uniform `evalPoint : Fin (b + t) → K` over a degree-`d` finite field extension `K / K₀`
(`|K| = |K₀|^d`), whenever `S ≤ 2 ^ b`, `k₀ < 2 ^ b`, and `1 ≤ t`, the probability that
`SuffixKerSurj` (`A_eq(ker(A_coset)) = K`) fails is at most:
`(b + t) / |K| + (∑_{j < d} |K₀|^j) * (|K₀|^(d-1) / |K|)^t`
(and hence also `≤ (b + t) / |K| + (∑_{j < d} |K₀|^j) * (|K₀|^(d-1) / (|K| - 1))^t`). -/
theorem unifProb_not_suffixKerSurj_le
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    (ι : K₀ →+* K) {d b t S k₀ : ℕ}
    (hcard : Fintype.card K = (Fintype.card K₀) ^ d)
    (hSb : S ≤ 2 ^ b) (hk₀b : k₀ < 2 ^ b)
    (xs : Fin k₀ → K₀) :
    let hSN : S ≤ 2 ^ (b + t) :=
      le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
    unifProb (id : (Fin (b + t) → K) → (Fin (b + t) → K))
      (fun evalPoint => ¬ SuffixKerSurj ι hSN xs (eqWeights evalPoint)) ≤
      ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t := by
  dsimp only
  have hSN : S ≤ 2 ^ (b + t) :=
    le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
  rw [unifProb_id_equiv (finAppendEquiv b t)]
  let E1 : (Fin b → K) × (Fin t → K) → Prop :=
    fun p => vanishingBlockScalar ι hk₀b xs p.1 = 0
  let E2 : (Fin b → K) × (Fin t → K) → Prop :=
    fun p => ∃ i : Fin t, p.2 i = 1
  let E3 : (Fin b → K) × (Fin t → K) → Prop :=
    fun p => (∀ i : Fin t, p.2 i ≠ 1) ∧ ¬ MobiusSpanTop ι p.2
  let BadPair : (Fin b → K) × (Fin t → K) → Prop :=
    fun p => ¬ SuffixKerSurj ι hSN xs (eqWeights (Fin.append p.1 p.2))
  have hsub : ∀ p : (Fin b → K) × (Fin t → K), BadPair p → (E1 p ∨ E2 p) ∨ E3 p := by
    intro ⟨zLo, zHi⟩ hbad
    by_cases h1 : vanishingBlockScalar ι hk₀b xs zLo = 0
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : ∃ i : Fin t, zHi i = 1
      · exact Or.inl (Or.inr h2)
      · push Not at h2
        by_cases h3 : MobiusSpanTop ι zHi
        · exact (hbad (suffixKerSurj_of_good_evalPoint ι hSb hk₀b xs zLo zHi h1 h2 h3)).elim
        · exact Or.inr ⟨h2, h3⟩
  have hmono : unifProb (id : (Fin b → K) × (Fin t → K) → _) BadPair ≤
      unifProb id E1 + unifProb id E2 + unifProb id E3 := by
    have h1 := unifProb_mono (id : (Fin b → K) × (Fin t → K) → _)
      (E₁ := BadPair) (E₂ := fun p => (E1 p ∨ E2 p) ∨ E3 p) hsub
    have h2 := unifProb_or_le (id : (Fin b → K) × (Fin t → K) → _) (fun p => E1 p ∨ E2 p) E3
    have h3 := unifProb_or_le (id : (Fin b → K) × (Fin t → K) → _) E1 E2
    linarith only [h1, h2, h3]
  have hE1 : unifProb (id : (Fin b → K) × (Fin t → K) → _) E1 ≤ (b : ℝ) / (Fintype.card K : ℝ) := by
    rw [unifProb_id_prod_fst (E := fun zLo => vanishingBlockScalar ι hk₀b xs zLo = 0)]
    exact unifProb_vanishingBlockScalar_eq_zero_le ι hk₀b xs
  have hE2 : unifProb (id : (Fin b → K) × (Fin t → K) → _) E2 ≤ (t : ℝ) / (Fintype.card K : ℝ) := by
    rw [unifProb_id_prod_snd (E := fun zHi : Fin t → K => ∃ i : Fin t, zHi i = 1)]
    exact unifProb_exists_eq_one_le t
  have hE3 : unifProb (id : (Fin b → K) × (Fin t → K) → _) E3 ≤
      (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
        ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t := by
    rw [unifProb_id_prod_snd (E := fun zHi : Fin t → K => (∀ i : Fin t, zHi i ≠ 1) ∧ ¬ MobiusSpanTop ι zHi)]
    exact unifProb_mobius_span_ne_top_le ι hcard
  change unifProb (id : (Fin b → K) × (Fin t → K) → _) BadPair ≤ _
  calc unifProb (id : (Fin b → K) × (Fin t → K) → _) BadPair
      ≤ unifProb id E1 + unifProb id E2 + unifProb id E3 := hmono
    _ ≤ (b : ℝ) / (Fintype.card K : ℝ) + (t : ℝ) / (Fintype.card K : ℝ) +
          (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
            ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t :=
        add_le_add (add_le_add hE1 hE2) hE3
    _ = ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
            ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t := by
        rw [← add_div]; push_cast; rfl

/-- Monotonicity comparison to the `(q^(d-1) / (q^d - 1))^t` form of the hyperplane bound. -/
theorem bad_evalPoint_bound_le_sub_one
    {K₀ K : Type*} [Field K₀] [Fintype K₀] [Field K] [Fintype K]
    {d b t : ℕ} :
    ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t ≤
      ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / ((Fintype.card K : ℝ) - 1)) ^ t := by
  have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hK1_pos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hK2
    linarith
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine pow_le_pow_left₀ (by positivity) ?_ t
    exact div_le_div_of_nonneg_left (by positivity) hK1_pos (by linarith)
  · exact Finset.sum_nonneg fun _ _ => by positivity

/-- Helper converting the standard layout condition `1 ≤ S ∧ S + k₀ ≤ 2^b` into `S ≤ 2^b ∧ k₀ < 2^b`. -/
theorem split_budget_of_pos_S {S k₀ b : ℕ} (hS : 1 ≤ S) (hSk : S + k₀ ≤ 2 ^ b) :
    S ≤ 2 ^ b ∧ k₀ < 2 ^ b := by
  omega

/-- **Marginalized Expected Algebraic TV Distance over Uniform `evalPoint ∈ K^{b+t}`:**
averages `tvDist (realZkWithWeightView ...) (simZkWithWeightMsbNeZeroView ...)` over uniform
`evalPoint : Fin (b + t) → K`; since `tvDist = 0` on every good `evalPoint` and `tvDist ≤ 1`
everywhere, the expected TV distance is bounded strictly by the bad-`evalPoint` probability! -/
theorem whir_zk_with_weight_msbNeZero_expected_tvDist_le
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C d b t S k₀ : ℕ}
    (hcard : Fintype.card K = (Fintype.card K₀) ^ d)
    (hSb : S ≤ 2 ^ b) (hk₀b : k₀ < 2 ^ b) (ht : 1 ≤ t)
    (fs : Fin C → Fin (2 ^ (b + t)) → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    {msbCoord : K} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → K)
    (γ : K) {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ (b + t)) → K) → RestView) :
    let hSN : S ≤ 2 ^ (b + t) :=
      le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
    unifExpect (id : (Fin (b + t) → K) → (Fin (b + t) → K))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView ι fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView ι hSN xs (eqWeights evalPoint) msbCoord msbWeights
            γ ρ round1ToR)) ≤
      ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / (Fintype.card K : ℝ)) ^ t := by
  classical
  have hSN : S ≤ 2 ^ (b + t) :=
    le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
  have hkS : k₀ + S ≤ 2 ^ (b + t) := by
    have h2t : 2 ≤ 2 ^ t := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) ht
      simpa using this
    rw [pow_add]
    have : 2 ^ b * 2 ≤ 2 ^ b * 2 ^ t := Nat.mul_le_mul_left (2 ^ b) h2t
    omega
  have hpt : ∀ evalPoint : Fin (b + t) → K,
      tvDist
        (realZkWithWeightView ι fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView ι hSN xs (eqWeights evalPoint) msbCoord msbWeights
          γ ρ round1ToR) ≤
      @ite _ (¬ SuffixKerSurj ι hSN xs (eqWeights evalPoint))
        (Classical.propDecidable _) (1 : ℝ) 0 := by
    intro evalPoint
    by_cases hgood : SuffixKerSurj ι hSN xs (eqWeights evalPoint)
    · rw [ite_eq_right (not_not.mpr hgood)]
      exact le_of_eq (whir_zk_with_weight_msbNeZero_tvDist_zero ι hSN hkS fs hxs hnz
        (eqWeights evalPoint) hmsb msbWeights hgood γ hρ round1ToR)
    · rw [ite_eq_left hgood]
      exact tvDist_le_one _ _
  have hexp_le :
      unifExpect (id : (Fin (b + t) → K) → (Fin (b + t) → K))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView ι fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView ι hSN xs (eqWeights evalPoint) msbCoord msbWeights
              γ ρ round1ToR)) ≤
      unifProb (id : (Fin (b + t) → K) → (Fin (b + t) → K))
        (fun evalPoint => ¬ SuffixKerSurj ι hSN xs (eqWeights evalPoint)) := by
    unfold unifExpect unifProb
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun evalPoint _ => ?_)
      (Nat.cast_nonneg _)
    exact hpt evalPoint
  exact hexp_le.trans (unifProb_not_suffixKerSurj_le ι hcard hSb hk₀b xs)

end RandomEvalPointBound

/-! ## 6. Concrete Goldilocks `Fp5Model` Numerical Bounds (`< 2^{-314}`) & Unindexed 64B-Salt HVZK -/

section ConcreteFp5AndUnindexed

/-- Strictly stronger inverse power-of-two inequality: `1 / 2^(n+1) < 1 / 2^n`. -/
theorem one_div_two_pow_succ_lt (n : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ (n + 1) < 1 / (2 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [pow_succ, one_div_lt_one_div (by linarith only [hpos]) hpos]
  linarith only [hpos]

theorem one_div_two_pow_succ_le (n : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ n :=
  le_of_lt (one_div_two_pow_succ_lt n)

/-- Generic symbolic helper avoiding literal-exponent unfolding in `ℝ`:
for any `k : ℕ`, if `28 * 2 ^ k ≤ p ^ 5` and `2 ^ (k + 20) ≤ p ^ 7` and `2 ≤ p` and `b + t ≤ 23`
and `11 ≤ t`, then `(b + t) / p^5 + (∑ j < 5, p^j) * (p^4 / (p^5 - 1))^t ≤ 1 / 2 ^ k`
(specifically `≤ (24 / 28) / 2 ^ k`)! -/
private theorem fp5_bad_bound_symbolic {p : ℝ} {b t k : ℕ}
    (hbt : b + t ≤ 23) (ht : 11 ≤ t) (hp2 : (2 : ℝ) ≤ p)
    (hp5 : (28 : ℝ) * (2 : ℝ) ^ k ≤ p ^ 5)
    (hp7 : (2 : ℝ) ^ (k + 20) ≤ p ^ 7) :
    ((b + t : ℕ) : ℝ) / p ^ 5 +
      (∑ j : Fin 5, p ^ j.val) * (p ^ 4 / (p ^ 5 - 1)) ^ t ≤
      1 / (2 : ℝ) ^ k := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hTk : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos h2_pos k
  have hp_pos : 0 < p := by linarith only [hp2]
  -- Term 1: `(b + t) / p^5 ≤ (23 / 28) * (1 / 2^k)`.
  have hterm1 : ((b + t : ℕ) : ℝ) / p ^ 5 ≤ (23 : ℝ) / 28 * (1 / (2 : ℝ) ^ k) := by
    have hbt_r : ((b + t : ℕ) : ℝ) ≤ 23 := by exact_mod_cast hbt
    calc ((b + t : ℕ) : ℝ) / p ^ 5
        ≤ 23 / ((28 : ℝ) * (2 : ℝ) ^ k) :=
          div_le_div₀ (by norm_num) hbt_r (mul_pos (by norm_num) hTk) hp5
      _ = (23 : ℝ) / 28 * (1 / (2 : ℝ) ^ k) := by
          rw [← div_div, div_eq_mul_one_div ((23 : ℝ) / 28)]
  -- Term 2: `(∑ j < 5, p^j) * (p^4 / (p^5 - 1))^t ≤ (1 / 28) * (1 / 2^k)`.
  have hsum_le : ∑ j : Fin 5, p ^ j.val ≤ 5 * p ^ 4 := by
    rw [Fin.sum_univ_five]
    have h1 : (1 : ℝ) ≤ p ^ 4 := one_le_pow₀ (by linarith only [hp2])
    have h2 : p ≤ p ^ 4 := le_self_pow₀ (by linarith only [hp2]) (by decide)
    have h3 : p ^ 2 ≤ p ^ 4 := pow_le_pow_right₀ (by linarith only [hp2]) (by decide)
    have h4 : p ^ 3 ≤ p ^ 4 := pow_le_pow_right₀ (by linarith only [hp2]) (by decide)
    change p ^ 0 + p ^ 1 + p ^ 2 + p ^ 3 + p ^ 4 ≤ 5 * p ^ 4
    rw [pow_zero, pow_one]
    linarith only [h1, h2, h3, h4]
  have hp5_ge2 : (2 : ℝ) ≤ p ^ 5 :=
    hp2.trans (le_self_pow₀ (by linarith only [hp2]) (by decide))
  have hden_pos : 0 < p ^ 5 - 1 := by linarith only [hp5_ge2]
  have hratio_le : p ^ 4 / (p ^ 5 - 1) ≤ 2 / p := by
    rw [div_le_div_iff₀ hden_pos hp_pos]
    have hmul : p ^ 4 * p = p ^ 5 := by ring
    linarith only [hmul, hp5_ge2]
  have hratio_le1 : 2 / p ≤ 1 := by
    rw [div_le_one hp_pos]; exact hp2
  have hpow_t : (p ^ 4 / (p ^ 5 - 1)) ^ t ≤ (2 / p) ^ 11 := by
    have h1 : (p ^ 4 / (p ^ 5 - 1)) ^ t ≤ (2 / p) ^ t :=
      pow_le_pow_left₀ (div_nonneg (pow_nonneg hp_pos.le 4) hden_pos.le) hratio_le t
    have h2 : (2 / p) ^ t ≤ (2 / p) ^ 11 :=
      pow_le_pow_of_le_one (div_nonneg h2_pos.le hp_pos.le) hratio_le1 ht
    exact h1.trans h2
  have hterm2 :
      (∑ j : Fin 5, p ^ j.val) * (p ^ 4 / (p ^ 5 - 1)) ^ t ≤
        (1 : ℝ) / 28 * (1 / (2 : ℝ) ^ k) := by
    have h20p : (0 : ℝ) < (2 : ℝ) ^ 20 := by norm_num
    calc (∑ j : Fin 5, p ^ j.val) * (p ^ 4 / (p ^ 5 - 1)) ^ t
        ≤ (5 * p ^ 4) * (2 / p) ^ 11 :=
          mul_le_mul hsum_le hpow_t
            (pow_nonneg (div_nonneg (pow_nonneg hp_pos.le 4) hden_pos.le) t)
            (mul_nonneg (by norm_num) (pow_nonneg hp_pos.le 4))
      _ = 10240 / p ^ 7 := by
          rw [div_pow]
          have hne : p ≠ 0 := hp_pos.ne'
          field_simp [hne]
          ring
      _ ≤ 10240 / (2 : ℝ) ^ (k + 20) := by
          have hk20p : (0 : ℝ) < (2 : ℝ) ^ (k + 20) := by
            rw [pow_add]; exact mul_pos hTk h20p
          exact div_le_div_of_nonneg_left (by norm_num) hk20p hp7
      _ ≤ (1 : ℝ) / 28 * (1 / (2 : ℝ) ^ k) := by
          rw [pow_add, one_div_mul_one_div,
            div_le_div_iff₀ (mul_pos hTk h20p) (mul_pos (by norm_num) hTk)]
          have h20 : (10240 : ℝ) * 28 ≤ (2 : ℝ) ^ 20 := by norm_num
          have hmul := mul_le_mul_of_nonneg_right h20 hTk.le
          linarith only [hmul]
  have hU_nonneg : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := div_nonneg zero_le_one hTk.le
  linarith only [hterm1, hterm2, hU_nonneg]

private theorem goldilocks_pow5_ge_28_mul_pow315 :
    (28 : ℝ) * (2 : ℝ) ^ 315 ≤ (Goldilocks.order : ℝ) ^ 5 := by
  have hnat : 28 * (2 ^ 200 * 2 ^ 115) ≤ Goldilocks.order ^ 5 := by
    unfold Goldilocks.order; decide
  have hexp : (2 : ℕ) ^ 315 = 2 ^ 200 * 2 ^ 115 := by
    rw [show (315 : ℕ) = 200 + 115 by decide, pow_add]
  have hnat' : 28 * 2 ^ 315 ≤ Goldilocks.order ^ 5 := by
    rw [hexp]; exact hnat
  exact_mod_cast hnat'

private theorem goldilocks_pow7_ge_pow335 :
    (2 : ℝ) ^ (315 + 20) ≤ (Goldilocks.order : ℝ) ^ 7 := by
  have hnat : 2 ^ 200 * 2 ^ 135 ≤ Goldilocks.order ^ 7 := by
    unfold Goldilocks.order; decide
  have hexp : (2 : ℕ) ^ (315 + 20) = 2 ^ 200 * 2 ^ 135 := by
    rw [show (315 + 20 : ℕ) = 200 + 135 by decide, pow_add]
  have hnat' : 2 ^ (315 + 20) ≤ Goldilocks.order ^ 7 := by
    rw [hexp]; exact hnat
  exact_mod_cast hnat'

/-- Concrete `Fp5Model` numerical bound (`≤ 1 / 2^315`, strictly `< 1 / 2^314`!):
for Goldilocks `p = 2^64 - 2^32 + 1`, `d = 5`, and ANY `b, t` with `b + t ≤ 23` and `11 ≤ t`
(covering BOTH `m = 22, b = 11, t = 11` for `hop4V7JParams .zk` / `hop4Cdhz25Params .zk` AND
`m = 23, b = 11, t = 12` for Option A `hop4V7JM23ZkParams` / `hop4Cdhz25M23ZkParams`),
`((b + t) / p^5) + (p^4 + p^3 + p^2 + p + 1) * (p^4 / (p^5 - 1))^t ≤ 1 / 2^315`! -/
theorem fp5_bad_evalPoint_bound_le_pow315 {b t : ℕ} (hbt : b + t ≤ 23) (ht : 11 ≤ t) :
    ((b + t : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) +
      (∑ j : Fin 5, (Fintype.card GoldilocksField : ℝ) ^ j.val) *
        ((Fintype.card GoldilocksField : ℝ) ^ 4 / ((Fintype.card Fp5Model : ℝ) - 1)) ^ t ≤
      1 / (2 : ℝ) ^ 315 := by
  have hcardFp : (Fintype.card GoldilocksField : ℝ) = (Goldilocks.order : ℝ) := by
    rw [ZMod.card]
  have hcardFp5 : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  rw [hcardFp, hcardFp5]
  have hp2 : (2 : ℝ) ≤ (Goldilocks.order : ℝ) := by
    have hnat : 2 ≤ Goldilocks.order := by unfold Goldilocks.order; decide
    exact_mod_cast hnat
  exact fp5_bad_bound_symbolic hbt ht hp2 goldilocks_pow5_ge_28_mul_pow315
    goldilocks_pow7_ge_pow335

/-- Corollary at the `1 / 2^314` threshold (`≤ 1 / 2^315 ≤ 1 / 2^314`). -/
theorem fp5_bad_evalPoint_bound_le_pow314 {b t : ℕ} (hbt : b + t ≤ 23) (ht : 11 ≤ t) :
    ((b + t : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) +
      (∑ j : Fin 5, (Fintype.card GoldilocksField : ℝ) ^ j.val) *
        ((Fintype.card GoldilocksField : ℝ) ^ 4 / ((Fintype.card Fp5Model : ℝ) - 1)) ^ t ≤
      1 / (2 : ℝ) ^ 314 :=
  (fp5_bad_evalPoint_bound_le_pow315 hbt ht).trans (one_div_two_pow_succ_le 314)

/-- Explicit expanded polynomial form for `m = 22, b = 11, t = 11`
(`hop4V7JParams .zk` & `hop4Cdhz25Params .zk`):
`22 / p^5 + (p^4 + p^3 + p^2 + p + 1) * (p^4 / (p^5 - 1))^11 ≤ 1 / 2^315` (`< 1 / 2^314`). -/
theorem fp5_bad_evalPoint_bound_m22_le_pow315 :
    let p : ℝ := (Goldilocks.order : ℝ)
    (22 : ℝ) / p ^ 5 + (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * (p ^ 4 / (p ^ 5 - 1)) ^ 11 ≤
      1 / (2 : ℝ) ^ 315 := by
  have h := fp5_bad_evalPoint_bound_le_pow315 (b := 11) (t := 11) (by decide) (by decide)
  rw [Fin.sum_univ_five, Fp5Model.card_fp5Model, ZMod.card, Nat.cast_pow] at h
  change ((11 + 11 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5 +
      ((Goldilocks.order : ℝ) ^ 0 + (Goldilocks.order : ℝ) ^ 1 + (Goldilocks.order : ℝ) ^ 2 +
        (Goldilocks.order : ℝ) ^ 3 + (Goldilocks.order : ℝ) ^ 4) *
      ((Goldilocks.order : ℝ) ^ 4 / ((Goldilocks.order : ℝ) ^ 5 - 1)) ^ 11 ≤
    1 / (2 : ℝ) ^ 315 at h
  have hcast : ((11 + 11 : ℕ) : ℝ) = (22 : ℝ) := by norm_num
  rw [hcast] at h
  simpa only [pow_zero, pow_one, add_comm, add_left_comm, add_assoc] using h

/-- Explicit expanded polynomial form for `m = 23, b = 11, t = 12`
(Option A `hop4V7JM23ZkParams` & `hop4Cdhz25M23ZkParams`):
`23 / p^5 + (p^4 + p^3 + p^2 + p + 1) * (p^4 / (p^5 - 1))^12 ≤ 1 / 2^315` (`< 1 / 2^314`). -/
theorem fp5_bad_evalPoint_bound_m23_le_pow315 :
    let p : ℝ := (Goldilocks.order : ℝ)
    (23 : ℝ) / p ^ 5 + (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * (p ^ 4 / (p ^ 5 - 1)) ^ 12 ≤
      1 / (2 : ℝ) ^ 315 := by
  have h := fp5_bad_evalPoint_bound_le_pow315 (b := 11) (t := 12) (by decide) (by decide)
  rw [Fin.sum_univ_five, Fp5Model.card_fp5Model, ZMod.card, Nat.cast_pow] at h
  change ((11 + 12 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5 +
      ((Goldilocks.order : ℝ) ^ 0 + (Goldilocks.order : ℝ) ^ 1 + (Goldilocks.order : ℝ) ^ 2 +
        (Goldilocks.order : ℝ) ^ 3 + (Goldilocks.order : ℝ) ^ 4) *
      ((Goldilocks.order : ℝ) ^ 4 / ((Goldilocks.order : ℝ) ^ 5 - 1)) ^ 12 ≤
    1 / (2 : ℝ) ^ 315 at h
  have hcast : ((11 + 12 : ℕ) : ℝ) = (23 : ℝ) := by norm_num
  rw [hcast] at h
  simpa only [pow_zero, pow_one, add_comm, add_left_comm, add_assoc] using h

/-- Shipped unindexed-leaf (`RO(payload || salt_64B)`) Merkle hiding bound with 64-byte salts. -/
theorem whir_salted_merkle_unindexed_hiding_64B {L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 := by
  have h := salted_leaf_unindexed_rom_indistinguishable depth rows opened D hD
  rw [card_salt64, Nat.cast_pow, Nat.cast_ofNat, add_div] at h
  exact h

/-- Concrete unindexed 64B-salt Merkle hiding margin for `L ≤ 2^28`, `N_RO ≤ 2^128`: `≤ 1 / 2^355`. -/
theorem whir_unindexed_merkle_64B_margin_28 {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 28) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
      ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ≤
      1 / (2 : ℝ) ^ 355 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 28 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 28 := hL
  have h1 : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 156 := by
    calc N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 28 := Nat.mul_le_mul hN hu
      _ = 2 ^ 156 := by rw [← pow_add]
  have h2 : (Finset.univ \ opened).card * (L - 1) ≤ 2 ^ 156 := by
    have hL1 : L - 1 ≤ 2 ^ 128 := by
      have h28 : (2 : ℕ) ^ 28 ≤ 2 ^ 128 := Nat.pow_le_pow_right two_pos (by decide)
      omega
    calc (Finset.univ \ opened).card * (L - 1) ≤ 2 ^ 28 * 2 ^ 128 := Nat.mul_le_mul hu hL1
      _ = 2 ^ 156 := by rw [mul_comm, ← pow_add]
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
      ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 157 := by
    have hnat : N_RO * (Finset.univ \ opened).card + (Finset.univ \ opened).card * (L - 1) ≤
        2 ^ 157 := by
      have h157 : (2 : ℕ) ^ 156 + 2 ^ 156 = 2 ^ 157 := by
        rw [show (157 : ℕ) = 156 + 1 by decide, pow_succ]; omega
      omega
    exact_mod_cast hnat
  rw [← add_div]
  calc ((N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 157 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 355 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 157 * (2 : ℝ) ^ 355 by rw [← pow_add]]
        field_simp

/-- **Standalone `verifyWhirZkWithWeightWith` Full-View HVZK (`msbCoord = 0`) with Shipped
Unindexed 64B-Salt Merkle Hiding (NO `hwLo`!):**
1. Exact algebraic `tvDist = 0` unconditionally for every `wEval` and every `msbWeights : Fin S → K`
   (`k₀ + S ≤ N`, `ρ ≠ 0`).
2. Shipped unindexed `UnindexedSaltedAns` 64-byte leaf-salt Merkle hiding
   `≤ N_RO * L_unopened / 2^512 + L_unopened * (L - 1) / 2^512`. -/
theorem whir_zk_with_weight_msbZero_unindexed_hvzk
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C N S k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (fs : Fin C → Fin N → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wEval : Fin N → K) (msbWeights : Fin S → K)
    (targets : Fin C → K) (htargets : ∀ c : Fin C, targets c = ∑ a : Fin N, wEval a * ι (fs c a))
    (γ : K) {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → K) → RestView)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist
      (realZkWithWeightView ι fs xs (eqHalfWeights wEval 0) (msbSparseWeights hSN msbWeights)
        γ ρ round1ToR)
      (simZkWithWeightMsbZeroView ι hSN xs wEval msbWeights targets γ ρ round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 :=
  ⟨whir_zk_with_weight_msbZero_tvDist_zero ι hSN hkS fs hxs hnz wEval msbWeights
      targets htargets γ hρ round1ToR,
   whir_salted_merkle_unindexed_hiding_64B depth rows opened D hD⟩

/-- **Standalone `verifyWhirZkWithWeightWith` Full-View HVZK (`msbCoord ≠ 0`, Live `F9 05`)
with Shipped Unindexed 64B-Salt Merkle Hiding (NO `hwLo`!):**
For ANY degree-`d` finite field extension `K / K₀` (`|K| = |K₀|^d`), `N = 2 ^ (b + t)` with
`S ≤ 2 ^ b`, `k₀ < 2 ^ b`, `1 ≤ t`, `msbCoord ≠ 0`, `ρ ≠ 0`, and ANY `msbWeights : Fin S → K`:
1. **Exact algebraic `tvDist = 0`** on every `evalPoint` satisfying `SuffixKerSurj`
   (`A_eq(ker(A_coset)) = K`), with ZERO `hwLo` hypothesis;
2. **Explicit random-`evalPoint` bad-challenge bound:**
   `Pr[¬ SuffixKerSurj] ≤ (b + t) / |K| + (∑_{j < d} |K₀|^j) * (|K₀|^(d-1) / |K|)^t`
   `≤ (b + t) / |K| + (∑_{j < d} |K₀|^j) * (|K₀|^(d-1) / (|K| - 1))^t`;
3. **Marginalized expected algebraic TV distance** over uniform `evalPoint : Fin (b + t) → K`
   bounded by the same negligible quantity;
4. **Shipped unindexed 64B-salt Merkle hiding (`UnindexedSaltedAns`):**
   `|realUnindexedMerkleGame - idealUnindexedMerkleGame| ≤ N_RO * L_unopened / 2^512 + L_unopened * (L - 1) / 2^512`. -/
theorem whir_zk_with_weight_msbNeZero_unindexed_hvzk
    {K₀ K RestView : Type*}
    [Field K₀] [Fintype K₀] [DecidableEq K₀]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype RestView]
    (ι : K₀ →+* K) {C d b t S k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hcard : Fintype.card K = (Fintype.card K₀) ^ d)
    (hSb : S ≤ 2 ^ b) (hk₀b : k₀ < 2 ^ b) (ht : 1 ≤ t)
    (fs : Fin C → Fin (2 ^ (b + t)) → K₀) {xs : Fin k₀ → K₀}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    {msbCoord : K} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → K)
    (γ : K) {ρ : K} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ (b + t)) → K) → RestView)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let hSN : S ≤ 2 ^ (b + t) :=
      le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
    (∀ evalPoint : Fin (b + t) → K,
      SuffixKerSurj ι hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView ι fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView ι hSN xs (eqWeights evalPoint) msbCoord msbWeights
          γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin (b + t) → K) → (Fin (b + t) → K))
      (fun evalPoint => ¬ SuffixKerSurj ι hSN xs (eqWeights evalPoint)) ≤
      ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / ((Fintype.card K : ℝ) - 1)) ^ t ∧
    unifExpect (id : (Fin (b + t) → K) → (Fin (b + t) → K))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView ι fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView ι hSN xs (eqWeights evalPoint) msbCoord msbWeights
            γ ρ round1ToR)) ≤
      ((b + t : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (∑ j : Fin d, (Fintype.card K₀ : ℝ) ^ j.val) *
          ((Fintype.card K₀ : ℝ) ^ (d - 1) / ((Fintype.card K : ℝ) - 1)) ^ t ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 := by
  have hSN : S ≤ 2 ^ (b + t) :=
    le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
  have hkS : k₀ + S ≤ 2 ^ (b + t) := by
    have h2t : 2 ≤ 2 ^ t := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) ht
      simpa using this
    rw [pow_add]
    have : 2 ^ b * 2 ≤ 2 ^ b * 2 ^ t := Nat.mul_le_mul_left (2 ^ b) h2t
    omega
  have hbad := (unifProb_not_suffixKerSurj_le (t := t) ι hcard hSb hk₀b xs).trans
    (bad_evalPoint_bound_le_sub_one (K₀ := K₀) (K := K))
  have hexp := (whir_zk_with_weight_msbNeZero_expected_tvDist_le ι hcard hSb hk₀b ht fs
    hxs hnz hmsb msbWeights γ hρ round1ToR).trans
    (bad_evalPoint_bound_le_sub_one (K₀ := K₀) (K := K))
  exact ⟨fun evalPoint hgood =>
      whir_zk_with_weight_msbNeZero_tvDist_zero ι hSN hkS fs hxs hnz (eqWeights evalPoint)
        hmsb msbWeights hgood γ hρ round1ToR,
    hbad,
    hexp,
    whir_salted_merkle_unindexed_hiding_64B depth rows opened D hD⟩

/-- **Concrete Goldilocks `Fp5Model` Hop-4 `F9 05` Standalone `verifyWhirZkWithWeightWith` HVZK:**
Ready for `WhirExt5Sound.lean` to instantiate for ALL Hop-4 ZK presets (`v7-J` & `CDHZ25` at both
`m = 22, b = 11, t = 11` and Option A `m = 23, b = 11, t = 12`, `L ≤ 2^28`, `N_RO ≤ 2^128`):
* Exact algebraic `tvDist = 0` on every good `evalPoint` (with NO `hwLo`!),
* Bad-`evalPoint` probability `≤ 1 / 2^315` (strictly `< 1 / 2^314`),
* Expected algebraic `tvDist` over uniform `evalPoint` `≤ 1 / 2^315` (strictly `< 1 / 2^314`),
* Shipped unindexed 64B-salt Merkle hiding `≤ N_RO * L_unopened / 2^512 + L_unopened * (L - 1) / 2^512 ≤ 1 / 2^355`. -/
theorem whir_zk_with_weight_hop4_fp5_unindexed_hvzk
    {RestView : Type*} [Fintype RestView]
    {C b t S k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hbt : b + t ≤ 23) (ht : 11 ≤ t)
    (hSb : S ≤ 2 ^ b) (hk₀b : k₀ < 2 ^ b)
    (hL : L ≤ 2 ^ 28) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin C → Fin (2 ^ (b + t)) → GoldilocksField) {xs : Fin k₀ → GoldilocksField}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ (b + t)) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let hSN : S ≤ 2 ^ (b + t) :=
      le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t))
    (∀ evalPoint : Fin (b + t) → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin (b + t) → Fp5Model) → (Fin (b + t) → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin (b + t) → Fp5Model) → (Fin (b + t) → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      1 / (2 : ℝ) ^ 355 := by
  have hcard : Fintype.card Fp5Model = (Fintype.card GoldilocksField) ^ 5 :=
    Fp5Model.card_fp5Model.trans (congrArg (· ^ 5) (ZMod.card Goldilocks.order).symm)
  have hmain := whir_zk_with_weight_msbNeZero_unindexed_hvzk Fp5Model.embedHom hcard hSb hk₀b
    (by omega : 1 ≤ t) fs hxs hnz hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  have hle := fp5_bad_evalPoint_bound_le_pow315 hbt ht
  have hmar := whir_unindexed_merkle_64B_margin_28 hL hN opened
  have h21 :
      unifProb (id : (Fin (b + t) → Fp5Model) → (Fin (b + t) → Fp5Model))
        (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom
          (le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t)))
          xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 := by
    have h1 := hmain.2.1
    rw [show (5 - 1 : ℕ) = 4 from rfl] at h1
    exact h1.trans hle
  have h22 :
      unifExpect (id : (Fin (b + t) → Fp5Model) → (Fin (b + t) → Fp5Model))
        (fun evalPoint =>
          tvDist
            (realZkWithWeightView Fp5Model.embedHom fs xs
              (eqHalfWeights (eqWeights evalPoint) msbCoord)
              (msbSparseWeights
                (le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t)))
                msbWeights) γ ρ round1ToR)
            (simZkWithWeightMsbNeZeroView Fp5Model.embedHom
              (le_trans hSb (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b t)))
              xs (eqWeights evalPoint) msbCoord msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 := by
    have h2 := hmain.2.2.1
    rw [show (5 - 1 : ℕ) = 4 from rfl] at h2
    exact h2.trans hle
  exact ⟨hmain.1, h21, h22, hmain.2.2.2, hmain.2.2.2.trans hmar⟩

/-- **Concrete Goldilocks `Fp5Model` Hop-4 Standalone `verifyWhirZkWithWeightWith` HVZK (`msbCoord = 0`):**
Unconditional exact algebraic `tvDist = 0` for EVERY `wEval` and EVERY `msbWeights : Fin S → Fp5Model`
(`k₀ + S ≤ N`, `ρ ≠ 0`, NO `hwLo`!) combined with shipped unindexed 64B-salt Merkle hiding
`≤ N_RO * L_unopened / 2^512 + L_unopened * (L - 1) / 2^512 ≤ 1 / 2^355` (`L ≤ 2^28`, `N_RO ≤ 2^128`). -/
theorem whir_zk_with_weight_hop4_fp5_msbZero_unindexed_hvzk
    {RestView : Type*} [Fintype RestView]
    {C N S k₀ L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSN : S ≤ N) (hkS : k₀ + S ≤ N)
    (hL : L ≤ 2 ^ 28) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin C → Fin N → GoldilocksField) {xs : Fin k₀ → GoldilocksField}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k₀, xs i ≠ 0)
    (wEval : Fin N → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin C → Fp5Model)
    (htargets : ∀ c : Fin C, targets c = ∑ a : Fin N, wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * N) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      1 / (2 : ℝ) ^ 355 := by
  have hmain := whir_zk_with_weight_msbZero_unindexed_hvzk Fp5Model.embedHom hSN hkS fs hxs hnz
    wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  have hmar := whir_unindexed_merkle_64B_margin_28 hL hN opened
  exact ⟨hmain.1, hmain.2, hmain.2.trans hmar⟩

end ConcreteFp5AndUnindexed

/-! ## Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.realZkWithWeightView_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.realZkWithWeightView_eq_comp

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbZero_tvDist_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbZero_tvDist_zero

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbNeZero_tvDist_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbNeZero_tvDist_zero

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.unifProb_not_suffixKerSurj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.unifProb_not_suffixKerSurj_le

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_le_pow315' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_le_pow315

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_le_pow314' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_le_pow314

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_m22_le_pow315' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_m22_le_pow315

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_m23_le_pow315' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.fp5_bad_evalPoint_bound_m23_le_pow315

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbZero_unindexed_hvzk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbZero_unindexed_hvzk

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbNeZero_unindexed_hvzk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_msbNeZero_unindexed_hvzk

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_hop4_fp5_unindexed_hvzk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_hop4_fp5_unindexed_hvzk

/--
info: 'Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_hop4_fp5_msbZero_unindexed_hvzk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZkWithWeight.whir_zk_with_weight_hop4_fp5_msbZero_unindexed_hvzk

end Cryptix.CertiWHIR.WhirZkWithWeight
