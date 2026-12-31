import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiWHIR.Exec.WhirRefines

/-!
# Hash-Only Compressed-Oracle XOF, Merkle Extraction & Non-Monotone QROM Bounds (`P0-1.B`)

Provides the unified hash-only QROM infrastructure for `Cryptix.CertiWHIR`:

1. **Self-contained non-monotone Zhandry compressed-oracle bound** (`compressedOracle_general_transition_bound`,
   `compressed_oracle_combined_bound`) and 128-bit PQ arithmetic wrappers.
2. **Hash-only QROM oracle spaces (`WhirQromX`, `WhirQromY`):**
   * `WhirQromX` has ONLY `.compress (dom : Blake2bDomain) (l r : Digest64)` and
     `.hash (dom : Blake2bDomain) (bs : BoundedBytes whirMaxHashBytes)` — **ZERO `.chal` constructor**!
   * `WhirQromY := Fin 25 → Digest64` — **ZERO independent `y.2.2` product**; every coordinate is a
     `Digest64` returned directly by `whirOracleOfDb D` on executable `compressPair`/`hashBytes` calls!
   * **`whirOracleOfDb_queries_hit_db`** proves every `V7Challenger` (`chInitWith`, `chFlushWith`,
     `chSqueezeBlockWith`, `powDigestWith`, `observeTaggedWith`) and `whirMerkleHasherWith` call
     hits the EXACT `.hash`/`.compress` keys of `D`!
3. **Exact constant-1 `FractionLE` bounds for `V7Challenger` XOF rejection sampling** (`xofScanExt5`,
   sequential `(zookRho, batchGamma)`, and coupled `PoW + q_0 queries + shiftRand0`).
4. **Deterministic database preimage & Merkle leaf extraction (`dbPreimage`, `dbExtractMerkleLeaf`)**
   with exact invariance under fresh inserts `u 0 ∉ dbTouchedDigests D` (`card ≤ 4 * dbSize D`)
   and exact agreement with accepted `prunedMmcs` openings under `¬ DbHasCollision whirObs D`!
-/

namespace Cryptix.CertiWHIR.Qrom

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Self-Contained Non-Monotone Zhandry Compressed-Oracle Bound -/

section NonMonoTransition

variable {S : Type*} [Fintype S]

/-- Finite-sum triangle inequality for `normQ`. -/
theorem normQ_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → QState S) :
    normQ (fun w => ∑ i ∈ s, F i w) ≤ ∑ i ∈ s, normQ (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change normQ (0 : QState S) ≤ 0
    rw [normQ_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd : (fun w => F a w + ∑ i ∈ s, F i w) = F a + (fun w => ∑ i ∈ s, F i w) := rfl
    rw [hadd]
    exact (normQ_add_le _ _).trans (add_le_add le_rfl ih)

end NonMonoTransition

section UnbadFiber

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- Fiber predicate selecting `none` or `some u` with `¬ G u`. -/
def fiberNotG {W Y : Type*} (G : Y → Prop) : W × Option Y → Prop
  | ⟨_, none⟩ => True
  | ⟨_, some u⟩ => ¬ G u

instance instDecidablePredFiberNotG {W Y : Type*} (G : Y → Prop) [DecidablePred G] :
    DecidablePred (fiberNotG (W := W) G)
  | ⟨_, none⟩ => isTrue trivial
  | ⟨_, some u⟩ => inferInstanceAs (Decidable (¬ G u))

/-- **Non-monotone fiber transition bound.** -/
theorem compressedOracleFiber_unbad_bound {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u))
    {G : Y → Prop} [DecidablePred G] {ε : ℝ}
    (hG : Cryptix.CertiFRI.Oracle.FractionLE G ε)
    (f : QState (W × Option Y))
    (hf0 : ∀ w, f (w, none) = 0)
    (hfG : ∀ w u, ¬ G u → f (w, some u) = 0) :
    sqNorm (proj (fiberNotG G) (compressedOracleFiber Vx f)) ≤ 20 * ε * sqNorm f := by
  classical
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hε0 : 0 ≤ ε := hG.nonneg
  set SG : Finset Y := Finset.univ.filter G
  have hcardG : (SG.card : ℝ) ≤ ε * N := hG.card_filter_le
  set g := decompFiber f
  set h := stdOracleFiber Vx g
  set k := decompFiber h
  set Sf : QState W := fun w => ∑ u : Y, f (w, some u)
  set μf : QState W := fun w => (((1 / N) : ℝ) : ℂ) * Sf w
  set Sh : QState W := fun w => ∑ u : Y, h (w, some u)
  set μh : QState W := fun w => (((1 / N) : ℝ) : ℂ) * Sh w
  set h0 : QState W := fun w => (((1 / Real.sqrt N) : ℝ) : ℂ) * h (w, none)
  have hsq_Sf : sqNorm Sf ≤ ε * N * sqNorm f := by
    have hpt : ∀ w : W, ‖Sf w‖ ^ 2 ≤ (SG.card : ℝ) * ∑ u : Y, ‖f (w, some u)‖ ^ 2 := by
      intro w
      have hsum_eq : Sf w = ∑ u ∈ SG, f (w, some u) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        have hnotG : ¬ G u := by simpa [SG] using hu
        exact hfG w u hnotG
      have htri : ‖Sf w‖ ^ 2 ≤ (∑ u ∈ SG, ‖f (w, some u)‖) ^ 2 := by
        rw [hsum_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le SG _) 2
      have hcs : (∑ u ∈ SG, ‖f (w, some u)‖) ^ 2 ≤ (SG.card : ℝ) * ∑ u ∈ SG, ‖f (w, some u)‖ ^ 2 := by
        have h' := Finset.sum_mul_sq_le_sq_mul_sq SG (fun _ : Y => (1 : ℝ))
          (fun u : Y => ‖f (w, some u)‖)
        simpa using h'
      have hsub : ∑ u ∈ SG, ‖f (w, some u)‖ ^ 2 ≤ ∑ u : Y, ‖f (w, some u)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)))
    have hsum_f : (∑ w : W, ∑ u : Y, ‖f (w, some u)‖ ^ 2) = sqNorm f := by
      simp only [sqNorm, Fintype.sum_prod_type, Fintype.sum_option, hf0, norm_zero,
        zero_pow two_ne_zero, zero_add]
    calc sqNorm Sf
        ≤ ∑ w : W, (SG.card : ℝ) * ∑ u : Y, ‖f (w, some u)‖ ^ 2 :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = (SG.card : ℝ) * ∑ w : W, ∑ u : Y, ‖f (w, some u)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (SG.card : ℝ) * sqNorm f := by rw [hsum_f]
      _ ≤ (ε * N) * sqNorm f := mul_le_mul_of_nonneg_right hcardG (sqNorm_nonneg f)
  have hsq_μf : sqNorm μf ≤ (ε / N) * sqNorm f := by
    have h1 : sqNorm μf = (1 / N ^ 2) * sqNorm Sf := by
      have hpt : ∀ w : W, ‖μf w‖ ^ 2 = (1 / N ^ 2) * ‖Sf w‖ ^ 2 := fun w => by
        change ‖(((1 / N) : ℝ) : ℂ) * Sf w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos),
          mul_pow, div_pow, one_pow]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N ^ 2) * sqNorm Sf
        ≤ (1 / N ^ 2) * (ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sf (by positivity)
      _ = (ε / N) * sqNorm f := by field_simp
  have hnorm_μf : normQ μf ≤ Real.sqrt (ε / N) * normQ f := by
    calc normQ μf = Real.sqrt (sqNorm μf) := rfl
      _ ≤ Real.sqrt ((ε / N) * sqNorm f) := Real.sqrt_le_sqrt hsq_μf
      _ = Real.sqrt (ε / N) * normQ f := Real.sqrt_mul (div_nonneg hε0 hNpos.le) _
  have hsq_gnone : sqNorm (fun w : W => g (w, none)) ≤ ε * sqNorm f := by
    have h1 : sqNorm (fun w : W => g (w, none)) = (1 / N) * sqNorm Sf := by
      have hpt : ∀ w : W, ‖g (w, none)‖ ^ 2 = (1 / N) * ‖Sf w‖ ^ 2 := fun w => by
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * Sf w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N) * sqNorm Sf
        ≤ (1 / N) * (ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sf (by positivity)
      _ = ε * sqNorm f := by field_simp
  have hsq_h0 : sqNorm h0 ≤ (ε / N) * sqNorm f := by
    have h1 : sqNorm h0 = (1 / N) * sqNorm (fun w : W => g (w, none)) := by
      have hpt : ∀ w : W, ‖h0 w‖ ^ 2 = (1 / N) * ‖g (w, none)‖ ^ 2 := fun w => by
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * g (w, none)‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N) * sqNorm (fun w : W => g (w, none))
        ≤ (1 / N) * (ε * sqNorm f) := mul_le_mul_of_nonneg_left hsq_gnone (by positivity)
      _ = (ε / N) * sqNorm f := by ring
  have hg_some : ∀ u : Y, (fun w' => g (w', some u)) = (fun w' => f (w', some u)) + (-μf) := by
    intro u; funext w'
    simp only [g, decompFiber, decomp1, hf0, mul_zero, add_zero, Pi.add_apply, Pi.neg_apply,
      μf, Sf, N]
    ring
  have hh_some : ∀ u : Y, (fun w => h (w, some u)) =
      Vx u (fun w' => f (w', some u)) + (-(Vx u μf)) := by
    intro u; funext w
    simp only [h, stdOracleFiber, hg_some u, (hVx u).map_add, (hVx u).map_neg, Pi.add_apply,
      Pi.neg_apply]
  set A : QState W := fun w => ∑ u ∈ SG, Vx u (fun w' => f (w', some u)) w
  set B : QState W := fun w => ∑ u : Y, -(Vx u μf w)
  have hSh_eq : Sh = A + B := by
    funext w
    have hsum1 : ∑ u : Y, Vx u (fun w' => f (w', some u)) w = A w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      have hnotG : ¬ G u := by simpa [SG] using hu
      have hfzero : (fun w' => f (w', some u)) = 0 := by funext w'; exact hfG w' u hnotG
      rw [hfzero, (hVx u).map_zero]; rfl
    simp only [Sh, Pi.add_apply, B, ← hsum1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => congrFun (hh_some u) w
  have hnorm_A : normQ A ≤ Real.sqrt (ε * N) * normQ f := by
    have htri : normQ A ≤ ∑ u ∈ SG, normQ (Vx u (fun w' => f (w', some u))) :=
      normQ_sum_le SG (fun u => Vx u (fun w' => f (w', some u)))
    have hunit : ∑ u ∈ SG, normQ (Vx u (fun w' => f (w', some u))) =
        ∑ u ∈ SG, normQ (fun w' => f (w', some u)) :=
      Finset.sum_congr rfl fun u _ => (hVx u).preserve_normQ _
    have hcs : (∑ u ∈ SG, normQ (fun w' => f (w', some u))) ^ 2 ≤
        (SG.card : ℝ) * ∑ u ∈ SG, (normQ (fun w' => f (w', some u))) ^ 2 := by
      have h' := Finset.sum_mul_sq_le_sq_mul_sq SG (fun _ : Y => (1 : ℝ))
        (fun u : Y => normQ (fun w' => f (w', some u)))
      simpa using h'
    have hsum_sq : ∑ u ∈ SG, (normQ (fun w' => f (w', some u))) ^ 2 ≤ sqNorm f := by
      simp_rw [normQ_sq]
      calc ∑ u ∈ SG, sqNorm (fun w' => f (w', some u))
          ≤ ∑ u : Y, sqNorm (fun w' => f (w', some u)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sqNorm_nonneg _
        _ = sqNorm f := by
            simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, hf0, norm_zero,
              zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    have hsq : (∑ u ∈ SG, normQ (fun w' => f (w', some u))) ^ 2 ≤ (ε * N) * sqNorm f :=
      hcs.trans (mul_le_mul hcardG hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hε0 hNpos.le))
    have hnonneg : 0 ≤ ∑ u ∈ SG, normQ (fun w' => f (w', some u)) :=
      Finset.sum_nonneg fun _ _ => normQ_nonneg _
    calc normQ A
        ≤ ∑ u ∈ SG, normQ (fun w' => f (w', some u)) := hunit ▸ htri
      _ = Real.sqrt ((∑ u ∈ SG, normQ (fun w' => f (w', some u))) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((ε * N) * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (ε * N) * normQ f := Real.sqrt_mul (mul_nonneg hε0 hNpos.le) _
  have hnorm_B : normQ B ≤ Real.sqrt (ε * N) * normQ f := by
    have htri : normQ B ≤ ∑ u : Y, normQ (-(Vx u μf)) :=
      normQ_sum_le Finset.univ (fun u => -(Vx u μf))
    have hunit : ∑ u : Y, normQ (-(Vx u μf)) = N * normQ μf := by
      have hpt : ∀ u : Y, normQ (-(Vx u μf)) = normQ μf := fun u => by
        rw [normQ_neg, (hVx u).preserve_normQ]
      simp [hpt, N]
    have hNmul : N * Real.sqrt (ε / N) = Real.sqrt (ε * N) := by
      calc N * Real.sqrt (ε / N)
          = Real.sqrt (N ^ 2) * Real.sqrt (ε / N) := by rw [Real.sqrt_sq hNpos.le]
        _ = Real.sqrt (N ^ 2 * (ε / N)) := (Real.sqrt_mul (sq_nonneg N) _).symm
        _ = Real.sqrt (ε * N) := by congr 1; field_simp
    calc normQ B
        ≤ N * normQ μf := hunit ▸ htri
      _ ≤ N * (Real.sqrt (ε / N) * normQ f) := mul_le_mul_of_nonneg_left hnorm_μf hNpos.le
      _ = (N * Real.sqrt (ε / N)) * normQ f := by ring
      _ = Real.sqrt (ε * N) * normQ f := by rw [hNmul]
  have hnorm_Sh : normQ Sh ≤ 2 * Real.sqrt (ε * N) * normQ f := by
    rw [hSh_eq]; have := normQ_add_le A B; linarith
  have hsq_Sh : sqNorm Sh ≤ 4 * ε * N * sqNorm f := by
    rw [← normQ_sq]
    have h1 := pow_le_pow_left₀ (normQ_nonneg Sh) hnorm_Sh 2
    calc (normQ Sh) ^ 2 ≤ (2 * Real.sqrt (ε * N) * normQ f) ^ 2 := h1
      _ = 4 * (Real.sqrt (ε * N)) ^ 2 * (normQ f) ^ 2 := by ring
      _ = 4 * (ε * N) * sqNorm f := by rw [Real.sq_sqrt (mul_nonneg hε0 hNpos.le), normQ_sq]
      _ = 4 * ε * N * sqNorm f := by ring
  have hsq_knone : sqNorm (fun w : W => k (w, none)) ≤ 4 * ε * sqNorm f := by
    have h1 : sqNorm (fun w : W => k (w, none)) = (1 / N) * sqNorm Sh := by
      have hpt : ∀ w : W, ‖k (w, none)‖ ^ 2 = (1 / N) * ‖Sh w‖ ^ 2 := fun w => by
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * Sh w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N) * sqNorm Sh
        ≤ (1 / N) * (4 * ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sh (by positivity)
      _ = 4 * ε * sqNorm f := by field_simp
  have hsq_μh : sqNorm μh ≤ 4 * (ε / N) * sqNorm f := by
    have h1 : sqNorm μh = (1 / N ^ 2) * sqNorm Sh := by
      have hpt : ∀ w : W, ‖μh w‖ ^ 2 = (1 / N ^ 2) * ‖Sh w‖ ^ 2 := fun w => by
        change ‖(((1 / N) : ℝ) : ℂ) * Sh w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos),
          mul_pow, div_pow, one_pow]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N ^ 2) * sqNorm Sh
        ≤ (1 / N ^ 2) * (4 * ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sh (by positivity)
      _ = 4 * (ε / N) * sqNorm f := by field_simp
  let v1 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0 | some u => if ¬ G u then -(Vx u μf p.1) else 0
  let v2 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0 | some u => if ¬ G u then -μh p.1 else 0
  let v3 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0 | some u => if ¬ G u then h0 p.1 else 0
  let kSome : QState (W × Option Y) := fun p => match p.2 with
    | none => 0 | some u => if ¬ G u then k (p.1, some u) else 0
  have hkSome_eq : kSome = (v1 + v2) + v3 := by
    funext ⟨w, o⟩
    cases o with
    | none => simp [kSome, v1, v2, v3]
    | some u =>
      by_cases hu : G u
      · simp [kSome, v1, v2, v3, hu]
      · have hfzero : (fun w' => f (w', some u)) = 0 := by funext w'; exact hfG w' u hu
        have hhu : h (w, some u) = -(Vx u μf w) := by
          have := congrFun (hh_some u) w
          rw [hfzero, (hVx u).map_zero] at this
          simpa using this
        simp only [kSome, v1, v2, v3, hu, not_false_eq_true, ↓reduceIte, Pi.add_apply]
        change h (w, some u) - μh w + h0 w = _
        rw [hhu]; ring
  have hsq_fam : ∀ (F : Y → QState W) (M : ℝ),
      (∀ u, ¬ G u → sqNorm (F u) ≤ M) → 0 ≤ M →
      sqNorm (fun p : W × Option Y => match p.2 with
        | none => 0 | some u => if ¬ G u then F u p.1 else 0) ≤ N * M := by
    intro F M hFM hM0
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, norm_zero,
      zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    calc ∑ u : Y, ∑ w : W, ‖if ¬ G u then F u w else 0‖ ^ 2
        ≤ ∑ _u : Y, M := Finset.sum_le_sum fun u _ => by
          by_cases hu : ¬ G u
          · simpa [hu, sqNorm] using hFM u hu
          · simpa [hu] using hM0
      _ = N * M := by simp [N]
  have hsqf0 : 0 ≤ sqNorm f := sqNorm_nonneg f
  have hv1 : normQ v1 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v1 ≤ ε * sqNorm f := by
      refine (hsq_fam (fun u => -(Vx u μf)) ((ε / N) * sqNorm f) (fun u _ => by
        rw [sqNorm_neg, (hVx u).preserve_sqNorm]; exact hsq_μf) (by positivity)).trans_eq ?_
      field_simp
    calc normQ v1 = Real.sqrt (sqNorm v1) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hv2 : normQ v2 ≤ 2 * Real.sqrt ε * normQ f := by
    have hsq : sqNorm v2 ≤ 4 * ε * sqNorm f := by
      refine (hsq_fam (fun _ => -μh) (4 * (ε / N) * sqNorm f) (fun _ _ => by
        rw [sqNorm_neg]; exact hsq_μh) (by positivity)).trans_eq ?_
      field_simp
    calc normQ v2 = Real.sqrt (sqNorm v2) := rfl
      _ ≤ Real.sqrt (4 * ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (4 * ε) * normQ f := Real.sqrt_mul (by positivity) _
      _ = 2 * Real.sqrt ε * normQ f := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hv3 : normQ v3 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v3 ≤ ε * sqNorm f := by
      refine (hsq_fam (fun _ => h0) ((ε / N) * sqNorm f) (fun _ _ => hsq_h0) (by positivity)).trans_eq ?_
      field_simp
    calc normQ v3 = Real.sqrt (sqNorm v3) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hnorm_kSome : normQ kSome ≤ 4 * Real.sqrt ε * normQ f := by
    rw [hkSome_eq]
    have h1 := normQ_add_le (v1 + v2) v3
    have h2 := normQ_add_le v1 v2
    linarith
  have hsq_kSome : sqNorm kSome ≤ 16 * ε * sqNorm f := by
    rw [← normQ_sq]
    have h1 := pow_le_pow_left₀ (normQ_nonneg kSome) hnorm_kSome 2
    calc (normQ kSome) ^ 2 ≤ (4 * Real.sqrt ε * normQ f) ^ 2 := h1
      _ = 16 * (Real.sqrt ε) ^ 2 * (normQ f) ^ 2 := by ring
      _ = 16 * ε * sqNorm f := by rw [Real.sq_sqrt hε0, normQ_sq]
  have hsplit : sqNorm (proj (fiberNotG G) k) =
      sqNorm (fun w : W => k (w, none)) + sqNorm kSome := by
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, proj, fiberNotG, kSome,
      ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    congr 1
  change sqNorm (proj (fiberNotG G) k) ≤ _
  rw [hsplit]
  linarith

omit [Nonempty Y] in
private theorem sqNorm_eq_sum_fibers' (φ : QState (COState (X × W) X Y)) :
    sqNorm φ = ∑ x : X, ∑ D_rest : {x' : X // x' ≠ x} → Option Y,
      sqNorm (fun p : W × Option Y => φ ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) := by
  rw [sqNorm, ← Equiv.sum_comp (coFiberEquiv X W Y).symm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, coFiberEquiv, Equiv.coe_fn_symm_mk, sqNorm]
  rfl

/-- **General (non-monotone) Zhandry compressed-oracle transition-norm theorem.** -/
theorem compressedOracle_general_transition_bound {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    {k : ℕ} {ε_enter ε_leave : ℝ} (hεe : 0 ≤ ε_enter) (_hεl : 0 ≤ ε_leave)
    (hEnter : ∀ D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) ε_enter)
    (hLeave : ∀ D x, dbSize D ≤ k → D x = none → Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) ε_leave)
    {ψ : QState (COState (X × W) X Y)}
    (hsupp : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      Real.sqrt (max (16 * ε_enter) (20 * ε_leave)) * normQ ψ := by
  set M : ℝ := max (16 * ε_enter) (20 * ε_leave)
  have hM0 : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ 16 * ε_enter) (le_max_left _ _)
  have hsq : sqNorm (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      M * sqNorm ψ := by
    rw [sqNorm_eq_sum_fibers', sqNorm_eq_sum_fibers' ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D_rest _ => ?_
    set D0 : X → Option Y := extendDB x D_rest none
    let f : QState (W × Option Y) :=
      fun q => proj (fun s : COState (X × W) X Y => ¬ Bad s.2) ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩
    let ψfib : QState (W × Option Y) :=
      fun q => ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩
    have hf_le : sqNorm f ≤ sqNorm ψfib := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hB : Bad (extendDB x D_rest q.2) <;> simp [f, ψfib, proj, hB]
    by_cases hsz : dbSize D0 ≤ k
    · by_cases hBD0 : Bad D0
      · let G : Y → Prop := fun u => ¬ Bad (Function.update D0 x (some u))
        have hG_frac : Cryptix.CertiFRI.Oracle.FractionLE G ε_leave :=
          hLeave D0 x hsz (extendDB_self x D_rest none) hBD0
        have hf0 : ∀ w, f (w, none) = 0 := fun w => by simp [f, proj, D0, hBD0]
        have hfG : ∀ w u, ¬ G u → f (w, some u) = 0 := fun w u hnotG => by
          have hBu : Bad (extendDB x D_rest (some u)) := by
            by_contra hnb
            exact hnotG (by simpa [G, D0, update_extendDB] using hnb)
          simp [f, proj, hBu]
        have hfib_eq :
            (fun p : W × Option Y =>
              proj (fun s : COState (X × W) X Y => Bad s.2)
                (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
                ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
            proj (fiberNotG G) (compressedOracleFiber (V x) f) := by
          funext ⟨w, o⟩
          have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
          dsimp only at hco
          cases o with
          | none => simp only [proj, fiberNotG, ↓reduceIte, hco]; exact ite_eq_left hBD0
          | some u =>
            have hiff : Bad (extendDB x D_rest (some u)) ↔ ¬ G u := by
              simp [G, D0, update_extendDB]
            simp only [proj, fiberNotG, hco, hiff]; rfl
        have htr := compressedOracleFiber_unbad_bound (hV x) hG_frac f hf0 hfG
        rw [hfib_eq]
        exact htr.trans (mul_le_mul (le_max_right _ _) hf_le (sqNorm_nonneg _) hM0)
      · let B : Y → Prop := fun u => Bad (Function.update D0 x (some u))
        have hB_frac : Cryptix.CertiFRI.Oracle.FractionLE B ε_enter :=
          hEnter D0 x hsz (extendDB_self x D_rest none) hBD0
        have hf_vanish : ∀ w u, B u → f (w, some u) = 0 := fun w u hBu => by
          have hBeq : Bad (extendDB x D_rest (some u)) := by
            simpa [B, D0, update_extendDB] using hBu
          simp [f, proj, hBeq]
        have hfib_eq :
            (fun p : W × Option Y =>
              proj (fun s : COState (X × W) X Y => Bad s.2)
                (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
                ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
            proj (fiberBad B) (compressedOracleFiber (V x) f) := by
          funext ⟨w, o⟩
          have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
          dsimp only at hco
          cases o with
          | none => simp only [proj, fiberBad, ↓reduceIte, hco]; exact ite_eq_right hBD0
          | some u =>
            have hiff : Bad (extendDB x D_rest (some u)) ↔ B u := by
              simp [B, D0, update_extendDB]
            simp only [proj, fiberBad, hco, hiff]; rfl
        have htr := compressedOracleFiber_transition_bound (hV x) hB_frac f hf_vanish
        have htr_sq : sqNorm (proj (fiberBad B) (compressedOracleFiber (V x) f)) ≤
            16 * ε_enter * sqNorm f := by
          rw [← normQ_sq]
          have hsq' := pow_le_pow_left₀ (normQ_nonneg _) htr 2
          calc (normQ _) ^ 2 ≤ (4 * Real.sqrt ε_enter * normQ f) ^ 2 := hsq'
            _ = 16 * (Real.sqrt ε_enter) ^ 2 * (normQ f) ^ 2 := by ring
            _ = 16 * ε_enter * sqNorm f := by rw [Real.sq_sqrt hεe, normQ_sq]
        rw [hfib_eq]
        exact htr_sq.trans (mul_le_mul (le_max_left _ _) hf_le (sqNorm_nonneg _) hM0)
    · have hf0 : f = 0 := by
        funext ⟨w, o⟩
        have hψ0 : ψ ⟨⟨x, w⟩, extendDB x D_rest o⟩ = 0 := by
          by_contra hne
          exact hsz ((dbSize_none_le_extend x D_rest o).trans (hsupp _ hne))
        simp [f, proj, hψ0]
      have hlhs0 :
          (fun p : W × Option Y =>
            proj (fun s : COState (X × W) X Y => Bad s.2)
              (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
              ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) = 0 := by
        funext ⟨w, o⟩
        have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
        dsimp only at hco
        simp only [proj, hco]
        change (if Bad (extendDB x D_rest o) then compressedOracleFiber (V x) f (w, o) else 0) = 0
        rw [hf0, (isUnitary_compressedOracleFiber (hV x)).map_zero]; simp
      rw [hlhs0, sqNorm_zero]
      exact mul_nonneg hM0 (sqNorm_nonneg _)
  calc normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ)))
      = Real.sqrt (sqNorm _) := rfl
    _ ≤ Real.sqrt (M * sqNorm ψ) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt M * normQ ψ := Real.sqrt_mul hM0 _

/-- Combined QROM progress bound for a (possibly non-monotone) database bad predicate. -/
theorem compressed_oracle_combined_bound
    {D_dig : Type*} [Fintype D_dig] [Nonempty D_dig]
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    {C1h C2h ε_rbr : ℝ} (hC1h : 0 ≤ C1h) (hC2h : 0 ≤ C2h) (hε0 : 0 ≤ ε_rbr)
    (ε_enter ε_leave : ℕ → ℝ)
    (hεe : ∀ k, 0 ≤ ε_enter k) (hεl : ∀ k, 0 ≤ ε_leave k)
    (hEnter : ∀ k D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) (ε_enter k))
    (hLeave : ∀ k D x, dbSize D ≤ k → D x = none → Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) (ε_leave k))
    (hEnter_le : ∀ k, 16 * ε_enter k ≤
      C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (hLeave_le : ∀ k, 20 * ε_leave k ≤
      C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (N : ℕ) :
    measProb (fun s => Bad s.2) (runAlg alg N) ≤
      (2 * C1h) * (N : ℝ) ^ 2 * ε_rbr +
      (2 * C2h) * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
  have hDpos : (0 : ℝ) < (Fintype.card D_dig : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℕ → ℝ := fun k =>
    Real.sqrt (C1h * ε_rbr) + Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
  have hStep : ∀ k < N,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        δ k * normQ (liftAdv (alg.advU k) (runAlg alg k)) := by
    intro k _
    rw [hO k]
    have htr := compressedOracle_general_transition_bound hV Bad (k := k) (hεe k) (hεl k)
      (hEnter k) (hLeave k)
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
        (runAlg_compressedOracle_dbSize hV alg hO k))
    have hmax_le : max (16 * ε_enter k) (20 * ε_leave k) ≤
        C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) :=
      max_le (hEnter_le k) (hLeave_le k)
    have hsqrt_le : Real.sqrt (max (16 * ε_enter k) (20 * ε_leave k)) ≤ δ k := by
      have ha : 0 ≤ C1h * ε_rbr := mul_nonneg hC1h hε0
      have hb : 0 ≤ C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) := by positivity
      have hsq : C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) ≤ (δ k) ^ 2 := by
        dsimp only [δ]
        have hcross : 0 ≤ Real.sqrt (C1h * ε_rbr) *
            Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      calc Real.sqrt (max (16 * ε_enter k) (20 * ε_leave k))
          ≤ Real.sqrt ((δ k) ^ 2) := Real.sqrt_le_sqrt (hmax_le.trans hsq)
        _ = δ k := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact htr.trans (mul_le_mul_of_nonneg_right hsqrt_le (normQ_nonneg _))
  have hprog := compressed_oracle_progress_prob alg Bad hEmpty δ N hStep
  have hsplit_sum : ∑ k ∈ Finset.range N, δ k =
      (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) +
      (∑ k ∈ Finset.range N, Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))) :=
    Finset.sum_add_distrib
  have h2sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have hterm1 : (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) ^ 2 = C1h * (N : ℝ) ^ 2 * ε_rbr := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg hC1h hε0)]
    ring
  have hterm2 := sum_sqrt_succ_sq_le (Ycard := (Fintype.card D_dig : ℝ)) hC2h hDpos N
  calc measProb (fun s => Bad s.2) (runAlg alg N)
      ≤ (∑ k ∈ Finset.range N, δ k) ^ 2 := hprog
    _ ≤ 2 * (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) ^ 2 +
        2 * (∑ k ∈ Finset.range N,
          Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))) ^ 2 := by
        rw [hsplit_sum]; exact h2sq _ _
    _ ≤ 2 * (C1h * (N : ℝ) ^ 2 * ε_rbr) + 2 * (C2h * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ)) :=
        add_le_add (le_of_eq (by rw [hterm1])) (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
    _ = (2 * C1h) * (N : ℝ) ^ 2 * ε_rbr + (2 * C2h) * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
        ring

end UnbadFiber

set_option maxRecDepth 4000 in
/-- Concrete 128-bit PQ arithmetic bound:
`32 * N^2 * ((15 / 16) / 2^261) + 400 * N^3 / |Digest64| ≤ (31 / 32) * (N / 2^128)^2`
for all `N ≤ 2^128` (strictly `< 1` and `≤ (N / 2^128)^2`!). -/
theorem whir_qrom_128_arith {N : ℕ} (hN : N ≤ 2 ^ 128) :
    (2 * 16 : ℝ) * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) +
      (2 * 200 : ℝ) * (N : ℝ) ^ 3 / (Fintype.card Digest64 : ℝ) ≤
      (31 / 32 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  rw [card_digest64]
  have hN_r : (N : ℝ) ≤ (2 : ℝ) ^ 128 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hN
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have h256 : (2 : ℝ) ^ 256 = ((2 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]
  have h261 : (2 : ℝ) ^ 261 = 32 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [show (261 : ℕ) = 5 + 256 by decide, pow_add, h256, show (2 : ℝ) ^ 5 = 32 by norm_num]
  have h512 : ((2 ^ 512 : ℕ) : ℝ) = (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← h256, ← pow_add]
  have h128pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have h256pos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  have ht1 : (2 * 16 : ℝ) * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) =
      (15 / 16 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    rw [h261, div_pow]
    generalize (2 : ℝ) ^ 128 = T at h128pos ⊢
    field_simp [h128pos.ne']; ring
  have h400 : (400 : ℝ) * (N : ℝ) / (2 : ℝ) ^ 256 ≤ 1 / 32 := by
    have h32pos : (0 : ℝ) < (32 : ℝ) := by norm_num
    rw [div_le_div_iff₀ h256pos h32pos, one_mul]
    have h12800 : (400 : ℝ) * 32 ≤ (2 : ℝ) ^ 14 := by norm_num
    have hpow : (2 : ℝ) ^ 14 * (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 256 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 14 + 128 ≤ 256)
    calc (400 : ℝ) * (N : ℝ) * 32
        = ((400 : ℝ) * 32) * (N : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ 14 * (2 : ℝ) ^ 128 :=
          mul_le_mul h12800 hN_r (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ 256 := hpow
  have ht2 : (2 * 200 : ℝ) * (N : ℝ) ^ 3 / ((2 ^ 512 : ℕ) : ℝ) ≤
      (1 / 32 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    rw [h512, div_pow]
    have hrew : (2 * 200 : ℝ) * (N : ℝ) ^ 3 / ((2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2) =
        ((400 : ℝ) * (N : ℝ) / (2 : ℝ) ^ 256) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ 128) ^ 2) := by
      generalize (2 : ℝ) ^ 256 = U at h256pos ⊢
      generalize (2 : ℝ) ^ 128 = T at h128pos ⊢
      field_simp [h256pos.ne', h128pos.ne']; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h400 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (add_le_add (le_of_eq ht1) ht2).trans_eq (by ring)

theorem whir_qrom_128_le_sq {N : ℕ} (hN : N ≤ 2 ^ 128) :
    (2 * 16 : ℝ) * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) +
      (2 * 200 : ℝ) * (N : ℝ) ^ 3 / (Fintype.card Digest64 : ℝ) ≤
      ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have h1 := whir_qrom_128_arith hN
  have hsq : (0 : ℝ) ≤ ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := sq_nonneg _
  refine h1.trans ?_
  generalize ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 = S at hsq ⊢
  linarith

set_option maxRecDepth 2000 in
theorem whir_qrom_128_lt_one {N : ℕ} (hN : N ≤ 2 ^ 128) :
    (2 * 16 : ℝ) * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) +
      (2 * 200 : ℝ) * (N : ℝ) ^ 3 / (Fintype.card Digest64 : ℝ) < (1 : ℝ) := by
  have h1 := whir_qrom_128_arith hN
  have h128pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hN_r : (N : ℝ) ≤ (2 : ℝ) ^ 128 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hN
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hratio : (N : ℝ) / (2 : ℝ) ^ 128 ≤ 1 := (div_le_one h128pos).mpr hN_r
  have hsq : ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤ 1 := by
    calc ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) h128pos.le) hratio 2
      _ = 1 := one_pow 2
  calc (2 * 16 : ℝ) * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 261) +
        (2 * 200 : ℝ) * (N : ℝ) ^ 3 / (Fintype.card Digest64 : ℝ)
      ≤ (31 / 32 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := h1
    _ ≤ (31 / 32 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ < 1 := by norm_num

set_option maxRecDepth 2000 in
theorem whir_qrom_128_decay {s N : ℕ} (hs : s ≤ 128) (hN : N ≤ 2 ^ (128 - s)) :
    ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have h128pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hspos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hratio : (N : ℝ) / (2 : ℝ) ^ 128 ≤ 1 / (2 : ℝ) ^ s := by
    rw [div_le_div_iff₀ h128pos hspos, one_mul]
    have hnat : N * 2 ^ s ≤ 2 ^ 128 := by
      calc N * 2 ^ s ≤ 2 ^ (128 - s) * 2 ^ s := Nat.mul_le_mul_right _ hN
        _ = 2 ^ ((128 - s) + s) := (pow_add 2 _ _).symm
        _ = 2 ^ 128 := by rw [Nat.sub_add_cancel hs]
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hr
    simpa only [Nat.cast_ofNat] using hr
  calc ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) h128pos.le) hratio 2
    _ = 1 / (2 : ℝ) ^ (2 * s) := by rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]

/-! ## 2. Hash-Only QROM Spaces (`WhirQromX`, `WhirQromY := Fin 25 → Digest64`) -/

/-- `Fintype` instance for the 25 `BLAKE2b-512` domain-separation tags. -/
noncomputable instance instFintypeBlake2bDomain : Fintype Blake2bDomain :=
  Fintype.ofList allBlake2bDomains (fun d => by cases d <;> decide)

/-- Finite byte-string space of length `≤ M` (`[Fintype]`, `[DecidableEq]`). -/
abbrev BoundedBytes (M : ℕ) : Type := Σ n : Fin (M + 1), Fin n.val → Fin 256

/-- Encode a `ByteArray` of size `≤ M` into `BoundedBytes M`. -/
def BoundedBytes.ofByteArray {M : ℕ} (bs : ByteArray) (h : bs.size ≤ M) : BoundedBytes M :=
  ⟨⟨bs.data.size, Nat.lt_succ_of_le h⟩, fun i =>
    ⟨(bs.data[i.val]'i.isLt).toNat, (bs.data[i.val]'i.isLt).toNat_lt⟩⟩

/-- Decode `BoundedBytes M` back to `ByteArray`. -/
def BoundedBytes.toByteArray {M : ℕ} (bb : BoundedBytes M) : ByteArray :=
  ⟨Array.ofFn fun i : Fin bb.1.val => UInt8.ofNat (bb.2 i).val⟩

theorem BoundedBytes.toByteArray_ofByteArray {M : ℕ} (bs : ByteArray) (h : bs.size ≤ M) :
    (BoundedBytes.ofByteArray bs h).toByteArray = bs := by
  cases bs with
  | mk d =>
    unfold BoundedBytes.ofByteArray BoundedBytes.toByteArray
    congr 1
    apply Array.ext
    · simp
    · intro i hi₁ hi₂
      simp only [Array.getElem_ofFn, UInt8.ofNat_toNat]

/-- Exact injectivity of `BoundedBytes.ofByteArray`. -/
theorem BoundedBytes.ofByteArray_injective {M : ℕ} {bs₁ bs₂ : ByteArray}
    (h₁ : bs₁.size ≤ M) (h₂ : bs₂.size ≤ M)
    (heq : BoundedBytes.ofByteArray bs₁ h₁ = BoundedBytes.ofByteArray bs₂ h₂) :
    bs₁ = bs₂ := by
  have h := congrArg BoundedBytes.toByteArray heq
  rwa [BoundedBytes.toByteArray_ofByteArray, BoundedBytes.toByteArray_ofByteArray] at h

/-- Maximum `hashBytes` preimage length across all `v7-J` and `CDHZ25` transparent and
MSB-blinded ZK runs (`≤ 32768 B`). -/
abbrev whirMaxHashBytes : ℕ := 32768

/-- **Hash-only finite QROM query domain (`WhirQromX` — ZERO `.chal` constructor!):**
* `.compress dom l r`: 2-to-1 `BLAKE2b-512` Merkle compression query,
* `.hash dom bs`: domain-separated `BLAKE2b-512` leaf / transcript / PoW / squeeze hash query. -/
inductive WhirQromX where
  | compress (dom : Blake2bDomain) (l r : Digest64)
  | hash (dom : Blake2bDomain) (bs : BoundedBytes whirMaxHashBytes)
  deriving DecidableEq

abbrev WhirQromXCode : Type :=
  (Blake2bDomain × Digest64 × Digest64) ⊕ (Blake2bDomain × BoundedBytes whirMaxHashBytes)

noncomputable def whirQromXEquiv : WhirQromX ≃ WhirQromXCode where
  toFun
    | .compress d l r => .inl (d, l, r)
    | .hash d bs => .inr (d, bs)
  invFun
    | .inl (d, l, r) => .compress d l r
    | .inr (d, bs) => .hash d bs
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl

@[irreducible]
noncomputable instance instFintypeWhirQromX : Fintype WhirQromX :=
  Fintype.ofEquiv WhirQromXCode whirQromXEquiv.symm

/-- **Unified `Digest64`-only QROM answer space (`WhirQromY := Fin 25 → Digest64`):**
* `y 0`: primary 64-byte `Digest64` output (returned on `.compress`, non-squeeze `.hash`, and
  `.whirSqueeze` at `ctr = 0`; observed by `whirObs`),
* `y 1 .. y 24`: 24 `Digest64` XOF squeeze blocks (`ctr = 0..23` for `.whirPow` coupled
  PoW+Query+Shift, or `ctr = 1..23` for non-PoW `.whirSqueeze` multi-block streams). -/
abbrev WhirQromY : Type := Fin 25 → Digest64

/-- Concrete `Digest64` observation function on `WhirQromX × WhirQromY`. -/
def whirObs : WhirQromX → WhirQromY → Option Digest64 := fun _ y => some (y 0)

theorem fractionLE_proj_fst {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun x : α × β => p x.1) e := by
  obtain ⟨S, hScard, hSp⟩ := hp
  refine ⟨S ×ˢ Finset.univ, ?_, fun x hx => Finset.mem_product.mpr ⟨hSp x.1 hx, Finset.mem_univ _⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  calc (S.card : ℝ) * (Fintype.card β : ℝ)
      ≤ (e * (Fintype.card α : ℝ)) * (Fintype.card β : ℝ) :=
        mul_le_mul_of_nonneg_right hScard (Nat.cast_nonneg _)
    _ = e * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring

theorem fractionLE_proj_snd {α β : Type*} [Fintype α] [Fintype β]
    {p : β → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun x : α × β => p x.2) e := by
  obtain ⟨S, hScard, hSp⟩ := hp
  refine ⟨Finset.univ ×ˢ S, ?_, fun x hx => Finset.mem_product.mpr ⟨Finset.mem_univ _, hSp x.2 hx⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  calc (Fintype.card α : ℝ) * (S.card : ℝ)
      ≤ (Fintype.card α : ℝ) * (e * (Fintype.card β : ℝ)) :=
        mul_le_mul_of_nonneg_left hScard (Nat.cast_nonneg _)
    _ = e * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring

theorem fractionLE_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β)
    {p : β → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun a : α => p (f a)) e := by
  obtain ⟨S, hScard, hSp⟩ := hp
  refine ⟨S.map f.symm.toEmbedding, ?_, fun a ha => ?_⟩
  · rw [Finset.card_map, Fintype.card_congr f]; exact hScard
  · exact Finset.mem_map.mpr ⟨f a, hSp (f a) ha, f.symm_apply_apply a⟩

theorem fractionLE_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι)
    {p : α i → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun f : (j : ι) → α j => p (f i)) e :=
  fractionLE_equiv (Equiv.piSplitAt i α)
    (fractionLE_proj_fst (β := (j : {j : ι // j ≠ i}) → α j) hp)

theorem fractionLE_finset_mem {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (S : Finset α) :
    FractionLE (fun a : α => a ∈ S) ((S.card : ℝ) / (Fintype.card α : ℝ)) := by
  refine ⟨S, ?_, fun _ h => h⟩
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_cancel₀ _ hpos.ne']

/-- Exact `1 / |Digest64|` hit bound for `whirObs`. -/
theorem whirObs_fractionLE (x : WhirQromX) (z : Digest64) :
    FractionLE (fun y : WhirQromY => whirObs x y = some z)
      (1 / (Fintype.card Digest64 : ℝ)) := by
  have hsingle : FractionLE (fun d : Digest64 => d = z) (1 / (Fintype.card Digest64 : ℝ)) := by
    refine ⟨{z}, ?_, fun d hd => Finset.mem_singleton.mpr hd⟩
    have hpos : (0 : ℝ) < Fintype.card Digest64 := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.card_singleton, Nat.cast_one, one_div, inv_mul_cancel₀ hpos.ne']
  exact (fractionLE_pi_eval (α := fun _ : Fin 25 => Digest64) 0 hsingle).mono_left
    fun _ hy => Option.some.inj hy

theorem whirObs_mem_finset_fractionLE (S : Finset Digest64) :
    FractionLE (fun y : WhirQromY => y 0 ∈ S) ((S.card : ℝ) / (Fintype.card Digest64 : ℝ)) :=
  fractionLE_pi_eval (α := fun _ : Fin 25 => Digest64) 0 (fractionLE_finset_mem S)

/-! ## 3. Exact Transcript Message Encodings, Decoders & `whirOracleOfDb` -/

/-- Exact 72-byte PoW hash message: `nonce_u64_le || state`. -/
def powMsg (nonce : UInt64) (st : Digest64) : ByteArray :=
  pushDigest64 (pushU64LE ByteArray.empty nonce) st

theorem powMsg_size (nonce : UInt64) (st : Digest64) : (powMsg nonce st).size = 72 := by
  unfold powMsg; rw [pushDigest64_size, pushU64LE_size]; rfl

theorem powMsg_size_le (nonce : UInt64) (st : Digest64) :
    (powMsg nonce st).size ≤ whirMaxHashBytes := by
  rw [powMsg_size]; unfold whirMaxHashBytes; omega

theorem powMsg_injective : Function.Injective (fun p : UInt64 × Digest64 => powMsg p.1 p.2) := by
  rintro ⟨n1, s1⟩ ⟨n2, s2⟩ h
  obtain ⟨hn, hs⟩ := pushDigest64_injective_both h
  exact Prod.ext (pushU64LE_injective ByteArray.empty hn) hs

/-- Exact 64-byte single-digest observation buffer. -/
def digest64Bytes (d : Digest64) : ByteArray :=
  pushDigest64 ByteArray.empty d

theorem digest64Bytes_size (d : Digest64) : (digest64Bytes d).size = 64 := by
  unfold digest64Bytes; rw [pushDigest64_size]; rfl

theorem digest64Bytes_injective : Function.Injective digest64Bytes :=
  pushDigest64_injective ByteArray.empty

/-- Exact 128-byte two-digest observation buffer (as produced by two consecutive `observeDigest64`s). -/
def digest64PairBytes (d0 d1 : Digest64) : ByteArray :=
  pushDigest64 ByteArray.empty d0 ++ pushDigest64 ByteArray.empty d1

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b := ByteArray.ext (Array.toList_inj.mp h)

theorem byteArray_size_append_eq (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  rw [ByteArray.size, ByteArray.size, ByteArray.size, ByteArray.data_append, Array.size_append]

theorem digest64PairBytes_size (d0 d1 : Digest64) : (digest64PairBytes d0 d1).size = 128 := by
  unfold digest64PairBytes
  rw [byteArray_size_append_eq, pushDigest64_size, pushDigest64_size]; rfl

theorem digest64PairBytes_injective :
    Function.Injective (fun p : Digest64 × Digest64 => digest64PairBytes p.1 p.2) := by
  rintro ⟨a0, a1⟩ ⟨b0, b1⟩ h
  have hl := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [digest64PairBytes, ByteArray.data_append, Array.toList_append] at hl
  have hlen : (pushDigest64 ByteArray.empty a0).data.toList.length =
      (pushDigest64 ByteArray.empty b0).data.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    change (pushDigest64 ByteArray.empty a0).size = (pushDigest64 ByteArray.empty b0).size
    simp only [pushDigest64_size]
  obtain ⟨h0, h1⟩ := List.append_inj hl hlen
  exact Prod.ext (pushDigest64_injective _ (byteArray_ext_toList h0))
    (pushDigest64_injective _ (byteArray_ext_toList h1))

/-- Exact 320-byte five-digest observation buffer (as produced by five consecutive
`observeDigest64` calls in `verifyWhirZkWithWeightWith ... (some em)`:
`root0 || dMaskTarget || dMsbCoord || dRDots || dMaskEval`). -/
def digest64FiveBytes (d0 d1 d2 d3 d4 : Digest64) : ByteArray :=
  (((digest64Bytes d0 ++ digest64Bytes d1) ++ digest64Bytes d2) ++ digest64Bytes d3) ++
    digest64Bytes d4

theorem digest64FiveBytes_size (d0 d1 d2 d3 d4 : Digest64) :
    (digest64FiveBytes d0 d1 d2 d3 d4).size = 320 := by
  unfold digest64FiveBytes
  simp only [byteArray_size_append_eq, digest64Bytes_size]

private theorem byteArray_append_digest64_inj (a b : ByteArray) (d1 d2 : Digest64)
    (hsz : a.size = b.size) (h : a ++ digest64Bytes d1 = b ++ digest64Bytes d2) :
    a = b ∧ d1 = d2 := by
  have hl := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hl
  have hlen : a.data.toList.length = b.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]; exact hsz
  obtain ⟨hab, hd⟩ := List.append_inj hl hlen
  exact ⟨byteArray_ext_toList hab, digest64Bytes_injective (byteArray_ext_toList hd)⟩

theorem digest64FiveBytes_injective :
    Function.Injective
      (fun p : Digest64 × Digest64 × Digest64 × Digest64 × Digest64 =>
        digest64FiveBytes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rintro ⟨a0, a1, a2, a3, a4⟩ ⟨b0, b1, b2, b3, b4⟩ h
  dsimp only [digest64FiveBytes] at h
  have ⟨h3, rfl⟩ := byteArray_append_digest64_inj _ _ a4 b4
    (by simp only [byteArray_size_append_eq, digest64Bytes_size]) h
  have ⟨h2, rfl⟩ := byteArray_append_digest64_inj _ _ a3 b3
    (by simp only [byteArray_size_append_eq, digest64Bytes_size]) h3
  have ⟨h1, rfl⟩ := byteArray_append_digest64_inj _ _ a2 b2
    (by simp only [byteArray_size_append_eq, digest64Bytes_size]) h2
  have ⟨h0, rfl⟩ := byteArray_append_digest64_inj _ _ a1 b1
    (by simp only [digest64Bytes_size]) h1
  have rfl0 : a0 = b0 := digest64Bytes_injective h0
  subst rfl0; rfl

theorem squeezeMsg_size_le (r : UInt64) (st : Digest64) (ctr : UInt64) :
    (squeezeMsg r st ctr).size ≤ whirMaxHashBytes := by
  rw [squeezeMsg_size]; unfold whirMaxHashBytes; omega

theorem encodeSumcheckRound_size (c0 c2 : GoldilocksExt5) :
    (encodeSumcheckRound c0 c2).size = 80 := by
  unfold encodeSumcheckRound
  rw [goldilocksExt5_pushBytes_size, goldilocksExt5_pushBytes_size]; rfl

theorem encodeSumcheckRound_injective :
    Function.Injective (fun p : GoldilocksExt5 × GoldilocksExt5 => encodeSumcheckRound p.1 p.2) := by
  rintro ⟨a0, a2⟩ ⟨b0, b2⟩ h
  obtain ⟨h0, h2⟩ := goldilocksExt5_pushBytes_injective_both h
  exact Prod.ext (goldilocksExt5_pushBytes_injective _ h0) h2

/-- Canonical partial decoders (inverses of `squeezeMsg`, `absorbMsg`, `powMsg`, etc.). -/
noncomputable def decodeSqueezeMsg (bs : ByteArray) : Option (UInt64 × Digest64 × UInt64) := by
  classical
  exact if h : ∃ t : UInt64 × Digest64 × UInt64, squeezeMsg t.1 t.2.1 t.2.2 = bs then
    some h.choose
  else none

theorem decodeSqueezeMsg_squeezeMsg (r : UInt64) (st : Digest64) (ctr : UInt64) :
    decodeSqueezeMsg (squeezeMsg r st ctr) = some (r, st, ctr) := by
  classical
  have hex : ∃ t : UInt64 × Digest64 × UInt64, squeezeMsg t.1 t.2.1 t.2.2 = squeezeMsg r st ctr :=
    ⟨(r, st, ctr), rfl⟩
  unfold decodeSqueezeMsg
  rw [dite_eq_left hex]
  exact congrArg some (squeezeMsg_injective hex.choose_spec)

theorem decodeSqueezeMsg_eq_some_iff {bs : ByteArray} {r ctr : UInt64} {st : Digest64} :
    decodeSqueezeMsg bs = some (r, st, ctr) ↔ squeezeMsg r st ctr = bs := by
  classical
  constructor
  · intro h
    unfold decodeSqueezeMsg at h
    split_ifs at h with hex
    injection h with ht
    exact (congrArg (fun t : UInt64 × Digest64 × UInt64 => squeezeMsg t.1 t.2.1 t.2.2) ht.symm).trans
      hex.choose_spec
  · rintro rfl; exact decodeSqueezeMsg_squeezeMsg r st ctr

noncomputable def decodeAbsorbMsg (bs : ByteArray) : Option (UInt64 × Digest64 × ByteArray) := by
  classical
  exact if h : ∃ t : UInt64 × Digest64 × ByteArray, absorbMsg t.1 t.2.1 t.2.2 = bs then
    some h.choose
  else none

theorem decodeAbsorbMsg_absorbMsg (r : UInt64) (st : Digest64) (pend : ByteArray) :
    decodeAbsorbMsg (absorbMsg r st pend) = some (r, st, pend) := by
  classical
  have hex : ∃ t : UInt64 × Digest64 × ByteArray, absorbMsg t.1 t.2.1 t.2.2 = absorbMsg r st pend :=
    ⟨(r, st, pend), rfl⟩
  unfold decodeAbsorbMsg
  rw [dite_eq_left hex]
  exact congrArg some (absorbMsg_injective hex.choose_spec)

theorem decodeAbsorbMsg_eq_some_iff {bs : ByteArray} {r : UInt64} {st : Digest64} {pend : ByteArray} :
    decodeAbsorbMsg bs = some (r, st, pend) ↔ absorbMsg r st pend = bs := by
  classical
  constructor
  · intro h
    unfold decodeAbsorbMsg at h
    split_ifs at h with hex
    injection h with ht
    exact (congrArg (fun t : UInt64 × Digest64 × ByteArray => absorbMsg t.1 t.2.1 t.2.2) ht.symm).trans
      hex.choose_spec
  · rintro rfl; exact decodeAbsorbMsg_absorbMsg r st pend

noncomputable def decodePowMsg (bs : ByteArray) : Option (UInt64 × Digest64) := by
  classical
  exact if h : ∃ t : UInt64 × Digest64, powMsg t.1 t.2 = bs then some h.choose else none

theorem decodePowMsg_powMsg (nonce : UInt64) (st : Digest64) :
    decodePowMsg (powMsg nonce st) = some (nonce, st) := by
  classical
  have hex : ∃ t : UInt64 × Digest64, powMsg t.1 t.2 = powMsg nonce st := ⟨(nonce, st), rfl⟩
  unfold decodePowMsg
  rw [dite_eq_left hex]
  exact congrArg some (powMsg_injective hex.choose_spec)

theorem decodePowMsg_eq_some_iff {bs : ByteArray} {nonce : UInt64} {st : Digest64} :
    decodePowMsg bs = some (nonce, st) ↔ powMsg nonce st = bs := by
  classical
  constructor
  · intro h
    unfold decodePowMsg at h
    split_ifs at h with hex
    injection h with ht
    exact (congrArg (fun t : UInt64 × Digest64 => powMsg t.1 t.2) ht.symm).trans hex.choose_spec
  · rintro rfl; exact decodePowMsg_powMsg nonce st

noncomputable def decodeDigest64 (bs : ByteArray) : Option Digest64 := by
  classical
  exact if h : ∃ d : Digest64, digest64Bytes d = bs then some h.choose else none

theorem decodeDigest64_digest64Bytes (d : Digest64) :
    decodeDigest64 (digest64Bytes d) = some d := by
  classical
  have hex : ∃ d', digest64Bytes d' = digest64Bytes d := ⟨d, rfl⟩
  unfold decodeDigest64
  rw [dite_eq_left hex]
  exact congrArg some (digest64Bytes_injective hex.choose_spec)

noncomputable def decodeDigest64Pair (bs : ByteArray) : Option (Digest64 × Digest64) := by
  classical
  exact if h : ∃ p : Digest64 × Digest64, digest64PairBytes p.1 p.2 = bs then some h.choose else none

theorem decodeDigest64Pair_eq (d0 d1 : Digest64) :
    decodeDigest64Pair (digest64PairBytes d0 d1) = some (d0, d1) := by
  classical
  have hex : ∃ p : Digest64 × Digest64, digest64PairBytes p.1 p.2 = digest64PairBytes d0 d1 :=
    ⟨(d0, d1), rfl⟩
  unfold decodeDigest64Pair
  rw [dite_eq_left hex]
  exact congrArg some (digest64PairBytes_injective hex.choose_spec)

noncomputable def decodeDigest64Five (bs : ByteArray) :
    Option (Digest64 × Digest64 × Digest64 × Digest64 × Digest64) := by
  classical
  exact if h : ∃ p : Digest64 × Digest64 × Digest64 × Digest64 × Digest64,
      digest64FiveBytes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = bs then some h.choose else none

theorem decodeDigest64Five_eq (d0 d1 d2 d3 d4 : Digest64) :
    decodeDigest64Five (digest64FiveBytes d0 d1 d2 d3 d4) = some (d0, d1, d2, d3, d4) := by
  classical
  have hex : ∃ p : Digest64 × Digest64 × Digest64 × Digest64 × Digest64,
      digest64FiveBytes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = digest64FiveBytes d0 d1 d2 d3 d4 :=
    ⟨(d0, d1, d2, d3, d4), rfl⟩
  unfold decodeDigest64Five
  rw [dite_eq_left hex]
  exact congrArg some (digest64FiveBytes_injective hex.choose_spec)

noncomputable def decodeExt5Bytes (bs : ByteArray) : Option GoldilocksExt5 := by
  classical
  exact if h : ∃ x : GoldilocksExt5, GoldilocksExt5.pushBytes ByteArray.empty x = bs then
    some h.choose
  else none

theorem decodeExt5Bytes_pushBytes (x : GoldilocksExt5) :
    decodeExt5Bytes (GoldilocksExt5.pushBytes ByteArray.empty x) = some x := by
  classical
  have hex : ∃ x', GoldilocksExt5.pushBytes ByteArray.empty x' =
      GoldilocksExt5.pushBytes ByteArray.empty x := ⟨x, rfl⟩
  unfold decodeExt5Bytes
  rw [dite_eq_left hex]
  exact congrArg some (goldilocksExt5_pushBytes_injective _ hex.choose_spec)

noncomputable def decodeSumcheckRound (bs : ByteArray) : Option (GoldilocksExt5 × GoldilocksExt5) := by
  classical
  exact if h : ∃ p : GoldilocksExt5 × GoldilocksExt5, encodeSumcheckRound p.1 p.2 = bs then
    some h.choose
  else none

theorem decodeSumcheckRound_eq (c0 c2 : GoldilocksExt5) :
    decodeSumcheckRound (encodeSumcheckRound c0 c2) = some (c0, c2) := by
  classical
  have hex : ∃ p : GoldilocksExt5 × GoldilocksExt5,
      encodeSumcheckRound p.1 p.2 = encodeSumcheckRound c0 c2 := ⟨(c0, c2), rfl⟩
  unfold decodeSumcheckRound
  rw [dite_eq_left hex]
  exact congrArg some (encodeSumcheckRound_injective hex.choose_spec)

/-- Canonical key builders in `WhirQromX`. -/
def squeezeBaseKey (r : UInt64) (st : Digest64) : WhirQromX :=
  .hash .whirSqueeze (BoundedBytes.ofByteArray (squeezeMsg r st 0) (squeezeMsg_size_le r st 0))

def powKey (nonce : UInt64) (st : Digest64) : WhirQromX :=
  .hash .whirPow (BoundedBytes.ofByteArray (powMsg nonce st) (powMsg_size_le nonce st))

theorem absorbMsg_digest64_size_le (r : UInt64) (st d : Digest64) :
    (absorbMsg r st (digest64Bytes d)).size ≤ whirMaxHashBytes := by
  rw [absorbMsg_size, digest64Bytes_size]; unfold whirMaxHashBytes; omega

theorem absorbMsg_digest64Pair_size_le (r : UInt64) (st d0 d1 : Digest64) :
    (absorbMsg r st (digest64PairBytes d0 d1)).size ≤ whirMaxHashBytes := by
  rw [absorbMsg_size, digest64PairBytes_size]; unfold whirMaxHashBytes; omega

theorem absorbMsg_digest64Five_size_le (r : UInt64) (st d0 d1 d2 d3 d4 : Digest64) :
    (absorbMsg r st (digest64FiveBytes d0 d1 d2 d3 d4)).size ≤ whirMaxHashBytes := by
  rw [absorbMsg_size, digest64FiveBytes_size]; unfold whirMaxHashBytes; omega

def absorb1Key (r : UInt64) (st d : Digest64) : WhirQromX :=
  .hash .whirAbsorb
    (BoundedBytes.ofByteArray (absorbMsg r st (digest64Bytes d)) (absorbMsg_digest64_size_le r st d))

def absorb2Key (r : UInt64) (st d0 d1 : Digest64) : WhirQromX :=
  .hash .whirAbsorb
    (BoundedBytes.ofByteArray (absorbMsg r st (digest64PairBytes d0 d1))
      (absorbMsg_digest64Pair_size_le r st d0 d1))

def absorb5Key (r : UInt64) (st d0 d1 d2 d3 d4 : Digest64) : WhirQromX :=
  .hash .whirAbsorb
    (BoundedBytes.ofByteArray (absorbMsg r st (digest64FiveBytes d0 d1 d2 d3 d4))
      (absorbMsg_digest64Five_size_le r st d0 d1 d2 d3 d4))

/-- Serialize an `Array GoldilocksExt5` as concatenated 40-byte canonical encodings (matching
the residual polynomial absorption loop in `verifyWhirCoreWith`). -/
def encodeExt5Arr (xs : Array GoldilocksExt5) : ByteArray :=
  xs.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty

private theorem foldl_pushExt5_size : ∀ (l : List GoldilocksExt5) (init : ByteArray),
    (l.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) init).size = init.size + 40 * l.length
  | [], init => by simp
  | x :: tl, init => by
    rw [List.foldl_cons, foldl_pushExt5_size, goldilocksExt5_pushBytes_size, List.length_cons]
    omega

theorem encodeExt5Arr_size (xs : Array GoldilocksExt5) :
    (encodeExt5Arr xs).size = 40 * xs.size := by
  unfold encodeExt5Arr
  rw [← Array.foldl_toList, foldl_pushExt5_size]
  have h0 : ByteArray.empty.size = 0 := rfl
  rw [h0, zero_add, Array.length_toList]

theorem encodeExt5Arr_injective : Function.Injective encodeExt5Arr := by
  have hlist : ∀ (l1 l2 : List GoldilocksExt5),
      l1.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty =
      l2.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty → l1 = l2 := by
    intro l1
    induction l1 using List.reverseRecOn with
    | nil =>
      intro l2 h
      cases l2 with
      | nil => rfl
      | cons y tl2 =>
        have hsz := congrArg ByteArray.size h
        rw [foldl_pushExt5_size, foldl_pushExt5_size] at hsz
        simp at hsz
    | append_singleton xs1 x1 ih =>
      intro l2 h
      induction l2 using List.reverseRecOn with
      | nil =>
        have hsz := congrArg ByteArray.size h
        rw [foldl_pushExt5_size, foldl_pushExt5_size] at hsz
        simp at hsz
      | append_singleton xs2 x2 _ =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
        obtain ⟨hpref, hx⟩ := goldilocksExt5_pushBytes_injective_both h
        rw [ih xs2 hpref, hx]
  intro a b h
  unfold encodeExt5Arr at h
  rw [← Array.foldl_toList, ← Array.foldl_toList] at h
  exact Array.toList_inj.mp (hlist a.toList b.toList h)

noncomputable def decodeExt5Arr (len : ℕ) (bs : ByteArray) : Option (Array GoldilocksExt5) := by
  classical
  exact if h : ∃ arr : Array GoldilocksExt5, arr.size = len ∧ encodeExt5Arr arr = bs then
    some h.choose
  else none

theorem decodeExt5Arr_eq {len : ℕ} {arr : Array GoldilocksExt5} (hsz : arr.size = len) :
    decodeExt5Arr len (encodeExt5Arr arr) = some arr := by
  classical
  have hex : ∃ arr' : Array GoldilocksExt5, arr'.size = len ∧ encodeExt5Arr arr' = encodeExt5Arr arr :=
    ⟨arr, hsz, rfl⟩
  unfold decodeExt5Arr
  rw [dite_eq_left hex]
  exact congrArg some (encodeExt5Arr_injective hex.choose_spec.2)

/-- PoW-coupled squeeze rounds across all 4 WHIR rounds (`r ∈ {8, 14, 20, 25}`). -/
def isWhirPowRound (r : UInt64) : Bool :=
  r == 8 || r == 14 || r == 20 || r == 25

/-- Non-PoW absorb-coupled squeeze rounds across Setup, Rounds `0..3`, and Terminal Sumcheck
(`r ∈ {1..6, 9..12, 15..18, 21..23, 26..34}`). -/
def isWhirAbsSqzRound (r : UInt64) : Bool :=
  (1 ≤ r.toNat && r.toNat ≤ 6) ||
  (9 ≤ r.toNat && r.toNat ≤ 12) ||
  (15 ≤ r.toNat && r.toNat ≤ 18) ||
  (21 ≤ r.toNat && r.toNat ≤ 23) ||
  (26 ≤ r.toNat && r.toNat ≤ 34)

theorem isWhirPowRound_disjoint_absSqz {r : UInt64}
    (habs : isWhirAbsSqzRound r = true) : isWhirPowRound r = false := by
  unfold isWhirAbsSqzRound at habs
  unfold isWhirPowRound
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at habs
  have hne : r ≠ 8 ∧ r ≠ 14 ∧ r ≠ 20 ∧ r ≠ 25 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at habs
  simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

/-- Coupled PoW parent lookup for any PoW-coupled round `r ∈ {8, 14, 20, 25}`:
given squeezed state `st`, returns the unique `yPow` from `D (powKey nonce stPrev) = some yPow`
chained through `D (absorb1Key r stPrev (yPow 0)) = some yAbs` with `yAbs 0 = st`. -/
noncomputable def powParentOfDb (D : WhirQromX → Option WhirQromY) (r : UInt64) (st : Digest64) :
    Option WhirQromY := by
  classical
  exact if h : ∃ t : Digest64 × Digest64 × UInt64 × WhirQromY × WhirQromY,
      D (absorb1Key r t.1 t.2.1) = some t.2.2.2.1 ∧ t.2.2.2.1 0 = st ∧
      D (powKey t.2.2.1 t.1) = some t.2.2.2.2 ∧ t.2.2.2.2 0 = t.2.1 then
    some h.choose.2.2.2.2
  else none

private theorem whirQromX_hash_inj {d₁ d₂ : Blake2bDomain}
    {b₁ b₂ : BoundedBytes whirMaxHashBytes}
    (h : WhirQromX.hash d₁ b₁ = WhirQromX.hash d₂ b₂) : d₁ = d₂ ∧ b₁ = b₂ := by
  cases h; exact ⟨rfl, rfl⟩

theorem absorb1Key_injective {r₁ r₂ : UInt64} {st₁ st₂ d₁ d₂ : Digest64}
    (h : absorb1Key r₁ st₁ d₁ = absorb1Key r₂ st₂ d₂) :
    r₁ = r₂ ∧ st₁ = st₂ ∧ d₁ = d₂ := by
  unfold absorb1Key at h
  have hbb := (whirQromX_hash_inj h).2
  have hbs := BoundedBytes.ofByteArray_injective
    (absorbMsg_digest64_size_le r₁ st₁ d₁) (absorbMsg_digest64_size_le r₂ st₂ d₂) hbb
  have htup : (r₁, st₁, digest64Bytes d₁) = (r₂, st₂, digest64Bytes d₂) :=
    @absorbMsg_injective (r₁, st₁, digest64Bytes d₁) (r₂, st₂, digest64Bytes d₂) hbs
  exact ⟨congrArg Prod.fst htup, congrArg (fun t => t.2.1) htup,
    digest64Bytes_injective (congrArg (fun t => t.2.2) htup)⟩

/-- Under `¬ DbHasCollision whirObs D`, `powParentOfDb D r st` uniquely recovers `yPow`. -/
theorem powParentOfDb_eq_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {r : UInt64} {stPrev dPow st : Digest64} {nonce : UInt64} {yAbs yPow : WhirQromY}
    (hAbs : D (absorb1Key r stPrev dPow) = some yAbs) (hAbs0 : yAbs 0 = st)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    powParentOfDb D r st = some yPow := by
  classical
  have hex : ∃ t : Digest64 × Digest64 × UInt64 × WhirQromY × WhirQromY,
      D (absorb1Key r t.1 t.2.1) = some t.2.2.2.1 ∧ t.2.2.2.1 0 = st ∧
      D (powKey t.2.2.1 t.1) = some t.2.2.2.2 ∧ t.2.2.2.2 0 = t.2.1 :=
    ⟨(stPrev, dPow, nonce, yAbs, yPow), hAbs, hAbs0, hPow, hPow0⟩
  unfold powParentOfDb
  rw [dite_eq_left hex]
  congr 1
  have hspec := hex.choose_spec
  rcases hch : hex.choose with ⟨stPrev', dPow', nonce', yAbs', yPow'⟩
  rw [hch] at hspec
  obtain ⟨hAbs', hAbs0', hPow', hPow0'⟩ := hspec
  dsimp only at hAbs' hAbs0' hPow' hPow0'
  have hAbsKey : absorb1Key r stPrev' dPow' = absorb1Key r stPrev dPow := by
    by_contra hne
    exact hNoCol ⟨_, _, hne, yAbs', yAbs, st, hAbs', hAbs, by simp [whirObs, hAbs0'],
      by simp [whirObs, hAbs0]⟩
  obtain ⟨_, hstEq, hdEq⟩ := absorb1Key_injective hAbsKey
  subst hstEq hdEq
  have hPowKey : powKey nonce' stPrev' = powKey nonce stPrev' := by
    by_contra hne
    exact hNoCol ⟨_, _, hne, yPow', yPow, dPow', hPow', hPow, by simp [whirObs, hPow0'],
      by simp [whirObs, hPow0]⟩
  rw [hPowKey] at hPow'
  exact Option.some.inj (hPow'.symm.trans hPow)

/-- For Round-0 transcript rounds `1 ≤ r ≤ 6`, look up the unique `.whirAbsorb` entry
`(xAbs, yAbs)` in `D` whose message decodes as `(r, _, _)` and whose primary output is
`yAbs 0 = st`. -/
noncomputable def absorbParentYOfDb (D : WhirQromX → Option WhirQromY) (r : UInt64) (st : Digest64) :
    Option WhirQromY := by
  classical
  exact if h : ∃ t : BoundedBytes whirMaxHashBytes × WhirQromY,
      D (.hash .whirAbsorb t.1) = some t.2 ∧ t.2 0 = st ∧
      ∃ stPrev pend, decodeAbsorbMsg t.1.toByteArray = some (r, stPrev, pend)
    then some h.choose.2
    else none

/-- Under `¬ DbHasCollision whirObs D`, `absorbParentYOfDb D r st` uniquely recovers `yAbs`. -/
theorem absorbParentYOfDb_eq_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {r : UInt64} {stPrev st : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs)
    (hAbs0 : yAbs 0 = st) :
    absorbParentYOfDb D r st = some yAbs := by
  classical
  let bb := BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz
  have hdec : decodeAbsorbMsg bb.toByteArray = some (r, stPrev, pend) := by
    simp [bb, BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]
  have hex : ∃ t : BoundedBytes whirMaxHashBytes × WhirQromY,
      D (.hash .whirAbsorb t.1) = some t.2 ∧ t.2 0 = st ∧
      ∃ stP pnd, decodeAbsorbMsg t.1.toByteArray = some (r, stP, pnd) :=
    ⟨(bb, yAbs), hAbs, hAbs0, stPrev, pend, hdec⟩
  unfold absorbParentYOfDb
  rw [dite_eq_left hex]
  congr 1
  have hspec := hex.choose_spec
  rcases hch : hex.choose with ⟨bb', yAbs'⟩
  rw [hch] at hspec
  obtain ⟨hAbs', hAbs0', _⟩ := hspec
  dsimp only at hAbs' hAbs0'
  have hKey : WhirQromX.hash .whirAbsorb bb' = WhirQromX.hash .whirAbsorb bb := by
    by_contra hne
    exact hNoCol ⟨_, _, hne, yAbs', yAbs, st, hAbs', hAbs, by simp [whirObs, hAbs0'],
      by simp [whirObs, hAbs0]⟩
  rw [hKey] at hAbs'
  exact Option.some.inj (hAbs'.symm.trans hAbs)

/-- Lightweight fallback digest for unqueried `D x = none` entries (avoids kernel `whnf`
ever unfolding 12-round RFC 7693 `BLAKE2b-512`; every verifier query hits `D x = some y`). -/
def whirFallbackDigest : Digest64 := V7Challenger.zeroDigest

/-- Parameterized hash-only `WhirHashOracle` backed by `D : WhirQromX → Option WhirQromY` and
round-schedule predicates `(isPow, isAbs)`. Used by both `whirOracleOfDb` (`R = 4`) and
`whirOracleOfDbFor R` (`R ∈ {4, 5, 6}`). -/
noncomputable def whirOracleOfPreds (isPow isAbs : UInt64 → Bool)
    (D : WhirQromX → Option WhirQromY) : WhirHashOracle where
  compressPair dom l r :=
    match D (.compress dom l r) with
    | some y => y 0
    | none => whirFallbackDigest
  hashBytes dom bs :=
    if dom == .whirSqueeze then
      match decodeSqueezeMsg bs with
      | some (r, st, ctr) =>
        if hctr : ctr.toNat < 24 then
          if isPow r then
            match powParentOfDb D r st with
            | some yPow => yPow ⟨ctr.toNat + 1, by omega⟩
            | none =>
              match D (squeezeBaseKey r st) with
              | some y => y ⟨ctr.toNat, by omega⟩
              | none => whirFallbackDigest
          else if isAbs r then
            match absorbParentYOfDb D r st with
            | some yAbs => yAbs ⟨ctr.toNat + 1, by omega⟩
            | none =>
              match D (squeezeBaseKey r st) with
              | some y => y ⟨ctr.toNat, by omega⟩
              | none => whirFallbackDigest
          else
            match D (squeezeBaseKey r st) with
            | some y => y ⟨ctr.toNat, by omega⟩
            | none => whirFallbackDigest
        else whirFallbackDigest
      | none => whirFallbackDigest
    else @dite _ (bs.size ≤ whirMaxHashBytes) (Classical.propDecidable _)
      (fun h =>
        match D (.hash dom (BoundedBytes.ofByteArray bs h)) with
        | some y => y 0
        | none => whirFallbackDigest)
      (fun _ => whirFallbackDigest)

/-- **Unified hash-only executable `WhirHashOracle` backed by `D : WhirQromX → Option WhirQromY`:**
every `.compress` and `.hash` call (including `V7Challenger` XOF squeezes across ALL 4 WHIR rounds
and terminal sumcheck — coupled with their `.whirAbsorb` parent on `isWhirAbsSqzRound` and with
their `.whirPow` parent on `isWhirPowRound ∈ {8, 14, 20, 25}`) reads directly from the SAME
`.compress`/`.hash` database `D` inspected by `WhirDbBad`! -/
noncomputable def whirOracleOfDb (D : WhirQromX → Option WhirQromY) : WhirHashOracle :=
  whirOracleOfPreds isWhirPowRound isWhirAbsSqzRound D

theorem whirOracleOfDb_compressPair_some {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} {y : WhirQromY}
    (hy : D (.compress dom l r) = some y) :
    (whirOracleOfDb D).compressPair dom l r = y 0 := by
  change (match D (.compress dom l r) with | some y => y 0 | none => whirFallbackDigest) = y 0
  rw [hy]

theorem whirOracleOfDb_hashBytes_ne_sqz {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} {y : WhirQromY}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hy : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = some y) :
    (whirOracleOfDb D).hashBytes dom bs = y 0 := by
  have hbeq : (dom == .whirSqueeze) = false := beq_false_of_ne hdom
  unfold whirOracleOfDb whirOracleOfPreds
  dsimp only
  rw [hbeq, ite_eq_right Bool.false_ne_true, dite_eq_left hsz, hy]

theorem whirOracleOfDb_hashBytes_sqz_other {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} {y : WhirQromY}
    (hrPow : isWhirPowRound r = false) (hrAbs : isWhirAbsSqzRound r = false) (hctr : ctr.toNat < 24)
    (hy : D (squeezeBaseKey r st) = some y) :
    (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) = y ⟨ctr.toNat, by omega⟩ := by
  unfold whirOracleOfDb whirOracleOfPreds
  dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  rw [dite_eq_left hctr, hrPow, ite_eq_right Bool.false_ne_true, hrAbs,
    ite_eq_right Bool.false_ne_true, hy]

theorem whirOracleOfDb_hashBytes_sqz_abs {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} {yAbs : WhirQromY}
    (hrAbs : isWhirAbsSqzRound r = true) (hctr : ctr.toNat < 24)
    (hap : absorbParentYOfDb D r st = some yAbs) :
    (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      yAbs ⟨ctr.toNat + 1, by omega⟩ := by
  have hrPow := isWhirPowRound_disjoint_absSqz hrAbs
  unfold whirOracleOfDb whirOracleOfPreds
  dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  rw [dite_eq_left hctr, hrPow, ite_eq_right Bool.false_ne_true, hrAbs, ite_eq_left rfl, hap]

theorem whirOracleOfDb_hashBytes_sqz_pow {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} {yPow : WhirQromY}
    (hrPow : isWhirPowRound r = true) (hctr : ctr.toNat < 24)
    (hpp : powParentOfDb D r st = some yPow) :
    (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      yPow ⟨ctr.toNat + 1, by omega⟩ := by
  unfold whirOracleOfDb whirOracleOfPreds
  dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  rw [dite_eq_left hctr, hrPow, ite_eq_left rfl, hpp]

attribute [irreducible] whirOracleOfDb

/-- **Explicit DB-Alignment Theorem (`whirOracleOfDb_queries_hit_db` — `P0-1`):**
Proves that EVERY oracle call executed by `verifyTransparentMultiWith` / `verifyZkMultiWith`
(Merkle `compressPair`, Merkle `hashRows`, `chInitWith`, `chFlushWith`, `observeTaggedWith`,
`powDigestWith`, and `chSqueezeBlockWith` across ALL 4 WHIR rounds `0..3` and terminal sumcheck)
hits the EXACT `.compress`/`.hash` entries of `D`! -/
theorem whirOracleOfDb_queries_hit_db (D : WhirQromX → Option WhirQromY) :
    -- (1) Merkle 2-to-1 compression hits `D (.compress .whirNode l r)`
    (∀ (leafDom : Blake2bDomain) (l r : Digest64) (y : WhirQromY),
      D (.compress .whirNode l r) = some y →
      (whirMerkleHasherWith (whirOracleOfDb D) leafDom).compress l r = y 0) ∧
    -- (2) Merkle leaf hash hits `D (.hash leafDom leaf)`
    (∀ (leafDom : Blake2bDomain) (leaf : ByteArray) (hsz : leaf.size ≤ whirMaxHashBytes)
        (y : WhirQromY),
      leafDom ≠ .whirSqueeze →
      D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz)) = some y →
      (whirMerkleHasherWith (whirOracleOfDb D) leafDom).hashRows #[leaf] = y 0) ∧
    -- (3) `chInitWith` hits `D (.hash .whirAbsorb (absorbMsg 0 zeroDigest seed))`
    (∀ (seed : ByteArray) (hsz : (absorbMsg 0 V7Challenger.zeroDigest seed).size ≤ whirMaxHashBytes)
        (y : WhirQromY),
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg 0 V7Challenger.zeroDigest seed) hsz)) =
        some y →
      (chInitWith (whirOracleOfDb D) seed .whirAbsorb .whirSqueeze).state = y 0) ∧
    -- (4) `chFlushWith` hits `D (.hash .whirAbsorb (absorbMsg (c.round + 1) c.state c.pending))`
    (∀ (c : V7Challenger), c.pending.size ≠ 0 → c.absorbDomain = .whirAbsorb →
      ∀ (hsz : (absorbMsg (c.round + 1) c.state c.pending).size ≤ whirMaxHashBytes) (y : WhirQromY),
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (c.round + 1) c.state c.pending) hsz)) =
        some y →
      (chFlushWith (whirOracleOfDb D) c).state = y 0) ∧
    -- (5) `observeTaggedWith` hits `D (.hash dom payload)` (`dom ≠ .whirSqueeze`)
    (∀ (ch : V7Challenger) (dom : Blake2bDomain) (payload : ByteArray),
      dom ≠ .whirSqueeze → ∀ (hsz : payload.size ≤ whirMaxHashBytes) (y : WhirQromY),
      D (.hash dom (BoundedBytes.ofByteArray payload hsz)) = some y →
      observeTaggedWith (whirOracleOfDb D) ch dom payload = ch.observeDigest64 (y 0)) ∧
    -- (6) `powDigestWith` hits `D (powKey nonce.val ch.state)` on flushed `ch`
    (∀ (ch : V7Challenger) (nonce : Goldilocks), ch.pending.size = 0 → ∀ (yPow : WhirQromY),
      D (powKey nonce.val ch.state) = some yPow →
      powDigestWith (whirOracleOfDb D) ch nonce = (ch, yPow 0)) ∧
    -- (7) `chSqueezeBlockWith` (`isWhirAbsSqzRound`, collision-free `D`) hits coupled `.whirAbsorb` parent
    (∀ (c : V7Challenger), c.pending.size = 0 → c.squeezeDomain = .whirSqueeze →
      isWhirAbsSqzRound c.round = true → ∀ (hctr : c.squeezeCtr.toNat < 24),
      ¬ DbHasCollision whirObs D →
      ∀ (stPrev : Digest64) (pend : ByteArray)
        (hsz : (absorbMsg c.round stPrev pend).size ≤ whirMaxHashBytes) (yAbs : WhirQromY),
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg c.round stPrev pend) hsz)) = some yAbs →
      yAbs 0 = c.state →
      (chSqueezeBlockWith (whirOracleOfDb D) c).2 =
        digest64Words (yAbs ⟨c.squeezeCtr.toNat + 1, by omega⟩)) ∧
    -- (8) `chSqueezeBlockWith` (`isWhirPowRound ∈ {8, 14, 20, 25}`, collision-free `D`) hits coupled `D (powKey nonce stPrev)`
    (∀ (c : V7Challenger), c.pending.size = 0 → c.squeezeDomain = .whirSqueeze →
      isWhirPowRound c.round = true → ∀ (hctr : c.squeezeCtr.toNat < 24),
      ¬ DbHasCollision whirObs D →
      ∀ (stPrev dPow : Digest64) (nonce : UInt64) (yAbs yPow : WhirQromY),
      D (absorb1Key c.round stPrev dPow) = some yAbs → yAbs 0 = c.state →
      D (powKey nonce stPrev) = some yPow → yPow 0 = dPow →
      (chSqueezeBlockWith (whirOracleOfDb D) c).2 =
        digest64Words (yPow ⟨c.squeezeCtr.toNat + 1, by omega⟩)) ∧
    -- (9) `chSqueezeBlockWith` (other rounds) hits `D (squeezeBaseKey c.round c.state)`
    (∀ (c : V7Challenger), c.pending.size = 0 → c.squeezeDomain = .whirSqueeze →
      isWhirPowRound c.round = false → isWhirAbsSqzRound c.round = false →
      ∀ (hctr : c.squeezeCtr.toNat < 24) (y : WhirQromY),
      D (squeezeBaseKey c.round c.state) = some y →
      (chSqueezeBlockWith (whirOracleOfDb D) c).2 = digest64Words (y ⟨c.squeezeCtr.toNat, by omega⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro leafDom l r y hy
    unfold whirMerkleHasherWith
    exact whirOracleOfDb_compressPair_some hy
  · intro leafDom leaf hsz y hne hy
    unfold whirMerkleHasherWith
    have hget : (#[leaf]).getD 0 ByteArray.empty = leaf := rfl
    dsimp only
    rw [hget]
    exact whirOracleOfDb_hashBytes_ne_sqz hne hsz hy
  · intro seed hsz y hy
    unfold chInitWith
    dsimp only
    have hmsg : pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++ seed =
        absorbMsg 0 V7Challenger.zeroDigest seed := rfl
    rw [hmsg]
    exact whirOracleOfDb_hashBytes_ne_sqz (by decide) hsz hy
  · intro c hne hab hsz y hy
    unfold chFlushWith
    have hbeq : (c.pending.size == 0) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hab]
    have hmsg : pushDigest64 (pushU64LE ByteArray.empty (c.round + 1)) c.state ++ c.pending =
        absorbMsg (c.round + 1) c.state c.pending := rfl
    rw [hmsg]
    exact whirOracleOfDb_hashBytes_ne_sqz (by decide) hsz hy
  · intro ch dom payload hdom hsz y hy
    unfold observeTaggedWith
    rw [whirOracleOfDb_hashBytes_ne_sqz hdom hsz hy]
  · intro ch nonce hemp yPow hyPow
    have hfl : chFlushWith (whirOracleOfDb D) ch = ch := by
      unfold chFlushWith; simp [hemp]
    unfold powDigestWith
    dsimp only
    rw [hfl]
    have hmsg : pushDigest64 (pushU64LE ByteArray.empty nonce.val) ch.state =
        powMsg nonce.val ch.state := rfl
    rw [hmsg]
    unfold powKey at hyPow
    rw [whirOracleOfDb_hashBytes_ne_sqz (by decide) (powMsg_size_le nonce.val ch.state) hyPow]
  · intro c hemp hsq hrAbs hctr hNoCol stPrev pend hsz yAbs hAbs hAbs0
    have hfl : chFlushWith (whirOracleOfDb D) c = c := by
      unfold chFlushWith; simp [hemp]
    have hap := absorbParentYOfDb_eq_of_noCol hNoCol hAbs hAbs0
    unfold chSqueezeBlockWith
    dsimp only
    rw [hfl, hsq]
    have hmsg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr =
        squeezeMsg c.round c.state c.squeezeCtr := rfl
    rw [hmsg, whirOracleOfDb_hashBytes_sqz_abs hrAbs hctr hap]
  · intro c hemp hsq hrPow hctr hNoCol stPrev dPow nonce yAbs yPow hAbs hAbs0 hPow hPow0
    have hfl : chFlushWith (whirOracleOfDb D) c = c := by
      unfold chFlushWith; simp [hemp]
    have hpp := powParentOfDb_eq_of_noCol hNoCol hAbs hAbs0 hPow hPow0
    unfold chSqueezeBlockWith
    dsimp only
    rw [hfl, hsq]
    have hmsg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr =
        squeezeMsg c.round c.state c.squeezeCtr := rfl
    rw [hmsg, whirOracleOfDb_hashBytes_sqz_pow hrPow hctr hpp]
  · intro c hemp hsq hrPow hrAbs hctr y hy
    have hfl : chFlushWith (whirOracleOfDb D) c = c := by
      unfold chFlushWith; simp [hemp]
    unfold chSqueezeBlockWith
    dsimp only
    rw [hfl, hsq]
    have hmsg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty c.round) c.state) c.squeezeCtr =
        squeezeMsg c.round c.state c.squeezeCtr := rfl
    rw [hmsg, whirOracleOfDb_hashBytes_sqz_other hrPow hrAbs hctr hy]

/-! ## 4. `dbTouchedDigests`, Deterministic `dbPreimage` & Merkle Leaf Extraction -/

/-- Pure list helper extracting digests from `(st, o1, o2, o5)` (`length ≤ 6`, never unfolds `decode*`). -/
def keyRefAbsorbAux (st : Digest64) (o1 : Option Digest64)
    (o2 : Option (Digest64 × Digest64))
    (o5 : Option (Digest64 × Digest64 × Digest64 × Digest64 × Digest64) := none) : List Digest64 :=
  match o1 with
  | some d0 => [st, d0]
  | none =>
    match o2 with
    | some (d0, d1) => [st, d0, d1]
    | none =>
      match o5 with
      | some (d0, d1, d2, d3, d4) => [st, d0, d1, d2, d3, d4]
      | none => [st]

private theorem keyRefAbsorbAux_length_le (st : Digest64) (o1 : Option Digest64)
    (o2 : Option (Digest64 × Digest64))
    (o5 : Option (Digest64 × Digest64 × Digest64 × Digest64 × Digest64)) :
    (keyRefAbsorbAux st o1 o2 o5).length ≤ 6 := by
  cases o1 with
  | some _ => simp [keyRefAbsorbAux]
  | none =>
    cases o2 with
    | some _ => simp [keyRefAbsorbAux]
    | none => cases o5 <;> simp [keyRefAbsorbAux]

/-- Pure list helper extracting digests from a decoded `.whirAbsorb` message (`length ≤ 6`). -/
noncomputable def keyRefAbsorbOpt (o : Option (UInt64 × Digest64 × ByteArray)) : List Digest64 :=
  match o with
  | some (_, st, pend) =>
    keyRefAbsorbAux st (decodeDigest64 pend) (decodeDigest64Pair pend) (decodeDigest64Five pend)
  | none => []

/-- Pure list helper extracting the state digest from a decoded `.whirSqueeze` message (`length ≤ 1`). -/
def keyRefSqzOpt (o : Option (UInt64 × Digest64 × UInt64)) : List Digest64 :=
  match o with
  | some (_, st, _) => [st]
  | none => []

/-- Pure list helper extracting the state digest from a decoded `.whirPow` message (`length ≤ 1`). -/
def keyRefPowOpt (o : Option (UInt64 × Digest64)) : List Digest64 :=
  match o with
  | some (_, st) => [st]
  | none => []

private theorem length_keyRefAbsorbOpt (o : Option (UInt64 × Digest64 × ByteArray)) :
    (keyRefAbsorbOpt o).length ≤ 6 := by
  rcases o with _ | ⟨_, st, pend⟩
  · simp [keyRefAbsorbOpt]
  · exact keyRefAbsorbAux_length_le st (decodeDigest64 pend) (decodeDigest64Pair pend)
      (decodeDigest64Five pend)

private theorem length_keyRefSqzOpt (o : Option (UInt64 × Digest64 × UInt64)) :
    (keyRefSqzOpt o).length ≤ 6 := by
  rcases o with _ | ⟨_, _, _⟩ <;> simp [keyRefSqzOpt]

private theorem length_keyRefPowOpt (o : Option (UInt64 × Digest64)) :
    (keyRefPowOpt o).length ≤ 6 := by
  rcases o with _ | ⟨_, _⟩ <;> simp [keyRefPowOpt]

/-- List of digests explicitly referenced inside a query key `x : WhirQromX` (`length ≤ 6`). -/
noncomputable def keyRefList : WhirQromX → List Digest64
  | .compress _ l r => [l, r]
  | .hash dom bb =>
    if dom == .whirAbsorb then keyRefAbsorbOpt (decodeAbsorbMsg bb.toByteArray)
    else if dom == .whirSqueeze then keyRefSqzOpt (decodeSqueezeMsg bb.toByteArray)
    else if dom == .whirPow then keyRefPowOpt (decodePowMsg bb.toByteArray)
    else []

private theorem keyRefList_length_le (x : WhirQromX) : (keyRefList x).length ≤ 6 := by
  cases x with
  | compress _ _ _ => simp [keyRefList]
  | hash dom bb =>
    dsimp only [keyRefList]
    split_ifs
    · exact length_keyRefAbsorbOpt (decodeAbsorbMsg bb.toByteArray)
    · exact length_keyRefSqzOpt (decodeSqueezeMsg bb.toByteArray)
    · exact length_keyRefPowOpt (decodePowMsg bb.toByteArray)
    · simp

/-- Digests explicitly referenced inside a query key `x : WhirQromX` (`card ≤ 6`). -/
noncomputable def keyRefDigests (x : WhirQromX) : Finset Digest64 :=
  (keyRefList x).toFinset

theorem keyRefDigests_card_le (x : WhirQromX) : (keyRefDigests x).card ≤ 6 :=
  (List.toFinset_card_le (keyRefList x)).trans (keyRefList_length_le x)

/-- All digests referenced in inputs of keys currently stored in `D` (`card ≤ 6 * dbSize D`). -/
noncomputable def dbMentionedDigests (D : WhirQromX → Option WhirQromY) : Finset Digest64 :=
  (Finset.univ.filter fun x : WhirQromX => (D x).isSome).biUnion keyRefDigests

/-- All primary output digests `y 0` currently stored in `D` (`card ≤ dbSize D`). -/
noncomputable def dbOutputDigests (D : WhirQromX → Option WhirQromY) : Finset Digest64 :=
  (Finset.univ.filter fun x : WhirQromX => (D x).isSome).image fun x =>
    match D x with | some y => y 0 | none => V7Challenger.zeroDigest

/-- Union of all input-mentioned and output digests in `D` (`card ≤ 7 * dbSize D`). -/
noncomputable def dbTouchedDigests (D : WhirQromX → Option WhirQromY) : Finset Digest64 :=
  dbMentionedDigests D ∪ dbOutputDigests D

theorem dbMentionedDigests_card_le (D : WhirQromX → Option WhirQromY) :
    (dbMentionedDigests D).card ≤ 6 * dbSize D := by
  unfold dbMentionedDigests dbSize
  calc ((Finset.univ.filter fun x => (D x).isSome).biUnion keyRefDigests).card
      ≤ ∑ x ∈ Finset.univ.filter fun x => (D x).isSome, (keyRefDigests x).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Finset.univ.filter fun x => (D x).isSome, 6 :=
        Finset.sum_le_sum fun x _ => keyRefDigests_card_le x
    _ = 6 * (Finset.univ.filter fun x => (D x).isSome).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem dbOutputDigests_card_le (D : WhirQromX → Option WhirQromY) :
    (dbOutputDigests D).card ≤ dbSize D :=
  Finset.card_image_le

theorem dbTouchedDigests_card_le (D : WhirQromX → Option WhirQromY) :
    (dbTouchedDigests D).card ≤ 7 * dbSize D := by
  unfold dbTouchedDigests
  have h1 := dbMentionedDigests_card_le D
  have h2 := dbOutputDigests_card_le D
  have h3 := Finset.card_union_le (dbMentionedDigests D) (dbOutputDigests D)
  omega

theorem mem_dbMentionedDigests {D : WhirQromX → Option WhirQromY} {x : WhirQromX} {d : Digest64}
    (hx : (D x).isSome) (hd : d ∈ keyRefDigests x) : d ∈ dbMentionedDigests D :=
  Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hd⟩

theorem mem_dbOutputDigests {D : WhirQromX → Option WhirQromY} {x : WhirQromX} {y : WhirQromY}
    (hx : D x = some y) : y 0 ∈ dbOutputDigests D :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩, by simp [hx]⟩

theorem mem_dbTouched_of_mentioned {D : WhirQromX → Option WhirQromY} {d : Digest64}
    (h : d ∈ dbMentionedDigests D) : d ∈ dbTouchedDigests D :=
  Finset.mem_union_left _ h

theorem mem_dbTouched_of_output {D : WhirQromX → Option WhirQromY} {d : Digest64}
    (h : d ∈ dbOutputDigests D) : d ∈ dbTouchedDigests D :=
  Finset.mem_union_right _ h

theorem noCol_update_of_not_output {D : WhirQromX → Option WhirQromY} {x : WhirQromX} {u : WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) (hx : D x = none) (hu : u 0 ∉ dbOutputDigests D) :
    ¬ DbHasCollision whirObs (Function.update D x (some u)) := by
  rintro ⟨x1, x2, hne, y1, y2, z, h1, h2, ho1, ho2⟩
  have hz1 : y1 0 = z := Option.some.inj ho1
  have hz2 : y2 0 = z := Option.some.inj ho2
  by_cases hx1 : x1 = x
  · subst hx1
    have hx2 : x2 ≠ x1 := hne.symm
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hx2] at h2
    injection h1 with hu1; subst hu1
    have hmem : u 0 ∈ dbOutputDigests D := by
      rw [hz1, ← hz2]; exact mem_dbOutputDigests h2
    exact hu hmem
  · by_cases hx2 : x2 = x
    · subst hx2
      rw [Function.update_of_ne hx1] at h1
      rw [Function.update_self] at h2
      injection h2 with hu2; subst hu2
      have hmem : u 0 ∈ dbOutputDigests D := by
        rw [hz2, ← hz1]; exact mem_dbOutputDigests h1
      exact hu hmem
    · rw [Function.update_of_ne hx1] at h1
      rw [Function.update_of_ne hx2] at h2
      exact hNoCol ⟨x1, x2, hne, y1, y2, z, h1, h2, ho1, ho2⟩

/-- Deterministic unique preimage lookup in `D` for a `Digest64`. -/
noncomputable def dbPreimage (D : WhirQromX → Option WhirQromY) (d : Digest64) : Option WhirQromX := by
  classical
  exact if h : ∃ x y, D x = some y ∧ y 0 = d then some h.choose else none

theorem dbPreimage_of_eq {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {x : WhirQromX} {y : WhirQromY} (h : D x = some y) :
    dbPreimage D (y 0) = some x := by
  classical
  have hex : ∃ x' y', D x' = some y' ∧ y' 0 = y 0 := ⟨x, y, h, rfl⟩
  unfold dbPreimage
  rw [dite_eq_left hex]
  congr 1
  obtain ⟨y', hx', hy'⟩ := hex.choose_spec
  by_contra hne
  exact hNoCol ⟨hex.choose, x, hne, y', y, y 0, hx', h, by simp [whirObs, hy'], rfl⟩

theorem dbPreimage_eq_some_iff {D : WhirQromX → Option WhirQromY} {d : Digest64} {x : WhirQromX}
    (h : dbPreimage D d = some x) :
    ∃ y, D x = some y ∧ y 0 = d := by
  classical
  unfold dbPreimage at h
  by_cases hex : ∃ x' y', D x' = some y' ∧ y' 0 = d
  · rw [dite_eq_left hex] at h
    injection h with hx; rw [← hx]; exact hex.choose_spec
  · rw [dite_eq_right hex] at h; cases h

/-- If `u 0 ≠ d`, inserting `(xNew, u)` into `D` NEVER changes `dbPreimage D d`! -/
theorem dbPreimage_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {d : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ d) :
    dbPreimage (Function.update D xNew (some u)) d = dbPreimage D d := by
  classical
  cases hp : dbPreimage D d with
  | some x =>
    obtain ⟨y, hy, hy0⟩ := dbPreimage_eq_some_iff hp
    have hneX : x ≠ xNew := fun h => by rw [h, hxNone] at hy; cases hy
    have hupd : Function.update D xNew (some u) x = some y := by
      rw [Function.update_of_ne hneX]; exact hy
    have hhex : ∃ x' y', Function.update D xNew (some u) x' = some y' ∧ y' 0 = d :=
      ⟨x, y, hupd, hy0⟩
    unfold dbPreimage
    rw [dite_eq_left hhex]
    congr 1
    obtain ⟨y', hx', hy'⟩ := hhex.choose_spec
    have hneNew : hhex.choose ≠ xNew := by
      intro h; rw [h, Function.update_self] at hx'; injection hx' with hu'; subst hu'
      exact hne hy'
    rw [Function.update_of_ne hneNew] at hx'
    by_contra hneq
    exact hNoCol ⟨hhex.choose, x, hneq, y', y, d, hx', hy, by simp [whirObs, hy'], by simp [whirObs, hy0]⟩
  | none =>
    unfold dbPreimage at hp ⊢
    by_cases hex : ∃ x' y', D x' = some y' ∧ y' 0 = d
    · rw [dite_eq_left hex] at hp; cases hp
    · by_cases hex' : ∃ x' y', Function.update D xNew (some u) x' = some y' ∧ y' 0 = d
      · obtain ⟨x', y', hx', hy'⟩ := hex'
        by_cases hxx : x' = xNew
        · subst hxx; rw [Function.update_self] at hx'; injection hx' with hu'; subst hu'
          exact absurd hy' hne
        · rw [Function.update_of_ne hxx] at hx'
          exact absurd ⟨x', y', hx', hy'⟩ hex
      · simp only [dite_eq_right hex']

/-- Pure helper selecting a Merkle child from an optional preimage key. -/
def merkleChildOfOpt (o : Option WhirQromX) (idx : Nat) : Option Digest64 :=
  match o with
  | none => none
  | some x =>
    match x with
    | .hash _ _ => none
    | .compress dom l r =>
      if dom == .whirNode then some (if idx % 2 = 0 then l else r) else none

/-- One-step deterministic Merkle child lookup from `(D, par, idx)`. -/
noncomputable def dbMerkleChild (D : WhirQromX → Option WhirQromY) (par : Digest64) (idx : Nat) :
    Option Digest64 :=
  merkleChildOfOpt (dbPreimage D par) idx

/-- Deterministic top-down binary Merkle node extraction from `(D, root, depth, idx)`. -/
noncomputable def dbExtractMerkleNode (D : WhirQromX → Option WhirQromY) (root : Digest64) :
    Nat → Nat → Option Digest64
  | 0, _ => some root
  | h + 1, idx => (dbExtractMerkleNode D root h (idx / 2)).bind fun par => dbMerkleChild D par idx

/-- Pure helper extracting leaf bytes from an optional preimage key. -/
def merkleLeafOfOpt (leafDom : Blake2bDomain) (o : Option WhirQromX) : Option ByteArray :=
  match o with
  | none => none
  | some x =>
    match x with
    | .compress _ _ _ => none
    | .hash dom bb => if dom == leafDom then some bb.toByteArray else none

/-- Deterministic Merkle leaf byte extraction from `(D, leafDom, root, logLeaves, idx)`. -/
noncomputable def dbExtractMerkleLeaf (D : WhirQromX → Option WhirQromY)
    (leafDom : Blake2bDomain) (root : Digest64) (logLeaves idx : Nat) : Option ByteArray :=
  (dbExtractMerkleNode D root logLeaves idx).bind fun leafDig =>
    merkleLeafOfOpt leafDom (dbPreimage D leafDig)

private theorem dbMerkleChild_mem_mentioned {D : WhirQromX → Option WhirQromY}
    {par d : Digest64} {idx : Nat} (h : dbMerkleChild D par idx = some d) :
    d ∈ dbMentionedDigests D := by
  unfold dbMerkleChild at h
  cases hpre : dbPreimage D par with
  | none =>
    rw [hpre] at h; cases h
  | some x =>
    rw [hpre] at h
    cases x with
    | hash _ _ => cases h
    | compress dom l r =>
      dsimp only [merkleChildOfOpt] at h
      by_cases hdom : (dom == .whirNode) = true
      · rw [ite_eq_left hdom] at h
        obtain ⟨y, hy, _⟩ := dbPreimage_eq_some_iff hpre
        injection h with hd
        have hxSome : (D (.compress dom l r)).isSome = true := by rw [hy]; rfl
        have hdMem : d ∈ keyRefDigests (.compress dom l r) := by
          unfold keyRefDigests keyRefList
          rw [List.mem_toFinset]
          by_cases hpar : idx % 2 = 0
          · rw [ite_eq_left hpar] at hd; rw [← hd]; exact List.mem_cons_self
          · rw [ite_eq_right hpar] at hd; rw [← hd]; exact List.mem_cons_of_mem _ List.mem_cons_self
        exact mem_dbMentionedDigests hxSome hdMem
      · rw [ite_eq_right hdom] at h; cases h

private theorem dbMerkleChild_update_of_ne {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {par : Digest64} {idx : Nat}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none) (hne : u 0 ≠ par) :
    dbMerkleChild (Function.update D xNew (some u)) par idx = dbMerkleChild D par idx := by
  unfold dbMerkleChild
  rw [dbPreimage_update_of_ne hNoCol hxNone hne]

/-- Every node returned by `dbExtractMerkleNode D root h idx` (when `root ∈ dbMentionedDigests D`)
lies in `dbMentionedDigests D`! -/
theorem dbExtractMerkleNode_mem_mentioned {D : WhirQromX → Option WhirQromY} {root : Digest64}
    (hroot : root ∈ dbMentionedDigests D) :
    ∀ (depth idx : Nat) (d : Digest64),
      dbExtractMerkleNode D root depth idx = some d → d ∈ dbMentionedDigests D
  | 0, _, _, h => by simp [dbExtractMerkleNode] at h; rw [← h]; exact hroot
  | depth + 1, idx, d, h => by
    unfold dbExtractMerkleNode at h
    rcases Option.bind_eq_some_iff.mp h with ⟨par, _, hch⟩
    exact dbMerkleChild_mem_mentioned hch

/-- Under `u 0 ∉ dbTouchedDigests D` and `root ∈ dbMentionedDigests D`, `dbExtractMerkleNode`
is completely invariant under `Function.update D xNew (some u)`! -/
theorem dbExtractMerkleNode_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root ∈ dbMentionedDigests D) :
    ∀ (depth idx : Nat),
      dbExtractMerkleNode (Function.update D xNew (some u)) root depth idx =
      dbExtractMerkleNode D root depth idx := by
  intro depth
  induction depth with
  | zero => intro _; rfl
  | succ depth ih =>
    intro idx
    change (dbExtractMerkleNode (Function.update D xNew (some u)) root depth (idx / 2)).bind
        (fun par => dbMerkleChild (Function.update D xNew (some u)) par idx) =
      (dbExtractMerkleNode D root depth (idx / 2)).bind (fun par => dbMerkleChild D par idx)
    rw [ih (idx / 2)]
    rcases Option.eq_none_or_eq_some (dbExtractMerkleNode D root depth (idx / 2)) with
      hpar | ⟨par, hpar⟩
    · rw [hpar, Option.bind_none, Option.bind_none]
    · rw [hpar, Option.bind_some, Option.bind_some]
      have hparMem := dbExtractMerkleNode_mem_mentioned hroot depth (idx / 2) par hpar
      have hne : u 0 ≠ par := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hparMem))
      exact dbMerkleChild_update_of_ne hNoCol hxNone hne

/-- Under `u 0 ∉ dbTouchedDigests D` and `root ∈ dbMentionedDigests D`, `dbExtractMerkleLeaf`
is completely invariant under `Function.update D xNew (some u)`! -/
theorem dbExtractMerkleLeaf_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {leafDom : Blake2bDomain} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root ∈ dbMentionedDigests D)
    (logLeaves idx : Nat) :
    dbExtractMerkleLeaf (Function.update D xNew (some u)) leafDom root logLeaves idx =
    dbExtractMerkleLeaf D leafDom root logLeaves idx := by
  unfold dbExtractMerkleLeaf
  rw [dbExtractMerkleNode_update_of_not_touched hNoCol hxNone hu hroot logLeaves idx]
  rcases Option.eq_none_or_eq_some (dbExtractMerkleNode D root logLeaves idx) with hnd | ⟨ld, hnd⟩
  · rw [hnd, Option.bind_none, Option.bind_none]
  · rw [hnd, Option.bind_some, Option.bind_some]
    have hldMem := dbExtractMerkleNode_mem_mentioned hroot logLeaves idx ld hnd
    have hne : u 0 ≠ ld := fun h => hu (mem_dbTouched_of_mentioned (h ▸ hldMem))
    rw [dbPreimage_update_of_ne hNoCol hxNone hne]

/-- Exact alignment between `whirClimbFold` and `dbExtractMerkleNode` when all climbed
`whirNode` compression pairs are recorded in collision-free `D`! -/
theorem dbExtractMerkleNode_of_climb {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {root : Digest64} :
    ∀ (path : List Digest64) (idx : Nat) (d : Digest64),
      whirClimbFold (whirOracleOfDb D) idx d path = root →
      (∀ p ∈ whirClimbPairs (whirOracleOfDb D) idx d path, (D (.compress .whirNode p.1 p.2)).isSome) →
      dbExtractMerkleNode D root path.length idx = some d := by
  intro path
  induction path with
  | nil =>
    intro idx d hclimb _
    simp only [whirClimbFold] at hclimb
    change some root = some d
    rw [hclimb]
  | cons sib rest ih =>
    intro idx d hclimb hrec
    simp only [whirClimbFold] at hclimb
    by_cases hmod : idx % 2 = 0
    · simp only [hmod, ↓reduceIte] at hclimb
      have hrecPair : (D (.compress .whirNode d sib)).isSome :=
        hrec (d, sib) (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons, true_or])
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrecPair
      have hparEq : (whirOracleOfDb D).compressPair .whirNode d sib = y 0 :=
        whirOracleOfDb_compressPair_some hy
      have hih := ih (idx / 2) _ hclimb (fun p hp =>
        hrec p (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons]; exact Or.inr hp))
      rw [List.length_cons]
      change (dbExtractMerkleNode D root rest.length (idx / 2)).bind
          (fun par => dbMerkleChild D par idx) = some d
      rw [hih, Option.bind_some, hparEq]
      unfold dbMerkleChild
      rw [dbPreimage_of_eq hNoCol hy]
      simp only [merkleChildOfOpt, beq_self_eq_true, ↓reduceIte, hmod]
    · simp only [hmod, ↓reduceIte] at hclimb
      have hrecPair : (D (.compress .whirNode sib d)).isSome :=
        hrec (sib, d) (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons, true_or])
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrecPair
      have hparEq : (whirOracleOfDb D).compressPair .whirNode sib d = y 0 :=
        whirOracleOfDb_compressPair_some hy
      have hih := ih (idx / 2) _ hclimb (fun p hp =>
        hrec p (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons]; exact Or.inr hp))
      rw [List.length_cons]
      change (dbExtractMerkleNode D root rest.length (idx / 2)).bind
          (fun par => dbMerkleChild D par idx) = some d
      rw [hih, Option.bind_some, hparEq]
      unfold dbMerkleChild
      rw [dbPreimage_of_eq hNoCol hy]
      simp only [merkleChildOfOpt, beq_self_eq_true, ↓reduceIte, hmod]

/-- Exact alignment between an accepted `prunedMmcs` opening and `dbExtractMerkleLeaf`! -/
theorem dbExtractMerkleLeaf_of_prunedOpening {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze)
    {root : Digest64} {logLeaves : Nat}
    {indices : Array Nat} {openedRows : Array (Array (Array ByteArray))}
    {proof : PrunedPaths Digest64}
    (hacc : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] indices openedRows proof = true)
    {q idx : Nat} {leaf : ByteArray}
    (hi : indices[q]? = some idx) (hr : openedRows[q]? = some #[#[leaf]])
    (hsz : leaf.size ≤ whirMaxHashBytes)
    (hrecLeaf : (D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz))).isSome)
    (hrecNodes : ∀ paths path,
      restorePaths (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
        #[{ width := 1, logHeight := logLeaves }] indices openedRows proof = some paths →
      paths[q]? = some path →
      ∀ p ∈ whirClimbPairs (whirOracleOfDb D) idx
        ((whirOracleOfDb D).hashBytes leafDom leaf) path,
        (D (.compress .whirNode p.1 p.2)).isSome) :
    dbExtractMerkleLeaf D leafDom root logLeaves idx = some leaf := by
  obtain ⟨paths, hrest, hver⟩ := prunedMmcs_accepts hacc
  have hv := hver
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hv
  have hqLt : q < indices.size := (Array.getElem?_eq_some_iff.mp hi).1
  have hop := hv.2 q hqLt
  rw [hi, hr] at hop
  cases hp : paths[q]? with
  | none => simp [hp] at hop
  | some path =>
    simp only [hp] at hop
    obtain ⟨_, hlen, hroot⟩ := Merkle.verifyOpening_eq_true hop
    have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
      simp [Merkle.maxLogHeight]
    have hgd : Merkle.groupDigest (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
        [{ width := 1, logHeight := logLeaves }] [#[leaf]] logLeaves =
        (whirOracleOfDb D).hashBytes leafDom leaf := by
      simp [Merkle.groupDigest, Merkle.groupRows, whirMerkleHasherWith]
    have hlenEq : path.length = logLeaves := by simpa [hmax] using hlen
    have hclimb : whirClimbFold (whirOracleOfDb D) idx
        ((whirOracleOfDb D).hashBytes leafDom leaf) path = root := by
      have hclimbAux : ∀ (p : List Digest64) (h idx' : Nat) (dig : Digest64),
          p.length ≤ h → h ≤ logLeaves →
          Merkle.climb (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
            [{ width := 1, logHeight := logLeaves }] [#[leaf]] h idx' dig p =
          whirClimbFold (whirOracleOfDb D) idx' dig p := by
        intro p
        induction p with
        | nil => intros; rfl
        | cons sib rest ih =>
          intro h idx' dig hpl hle
          have hlt : h - 1 < logLeaves := by simp at hpl; omega
          have hhf : Merkle.hasHeight [{ width := 1, logHeight := logLeaves }] (h - 1) = false := by
            simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
          simp only [Merkle.climb, Merkle.inject, hhf, Bool.false_eq_true, ↓reduceIte,
            Merkle.parent, whirMerkleHasherWith, whirClimbFold]
          split_ifs
          · exact ih (h - 1) (idx' / 2) _ (by simp at hpl; omega) (by omega)
          · exact ih (h - 1) (idx' / 2) _ (by simp at hpl; omega) (by omega)
      have h1 : Merkle.climb (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
          [{ width := 1, logHeight := logLeaves }] [#[leaf]] logLeaves idx
          ((whirOracleOfDb D).hashBytes leafDom leaf) path = root := by
        simpa [hmax, hgd] using hroot
      rw [hclimbAux path logLeaves idx _ hlenEq.le le_rfl] at h1
      exact h1
    have hnode := dbExtractMerkleNode_of_climb hNoCol path idx _ hclimb (hrecNodes paths path hrest hp)
    rw [hlenEq] at hnode
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrecLeaf
    have hdig : (whirOracleOfDb D).hashBytes leafDom leaf = y 0 :=
      whirOracleOfDb_hashBytes_ne_sqz hdom hsz hy
    unfold dbExtractMerkleLeaf
    rw [hnode, Option.bind_some, hdig, dbPreimage_of_eq hNoCol hy]
    simp only [merkleLeafOfOpt, beq_self_eq_true, ↓reduceIte, BoundedBytes.toByteArray_ofByteArray]

/-! ## 5. Tight `8 * ε` Fiber Enter Bound, Young's Inequality QROM Bound & `R`-Round Oracle (`R ≥ 2`) -/

section TightEnterAndYoung

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- Elementary complex-norm bound `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
private theorem norm_add_sq_le_two_mul (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Elementary complex-norm bound `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
private theorem norm_sub_sq_le_two_mul (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_sq_le_two_mul a (-b)
  simpa [sub_eq_add_neg] using h

/-- For any state `φ` on `W × Option Y`, the orthogonal `none`/`some` split gives
`sqNorm (φ_none / √N - avg_some φ) ≤ (2 / N) * sqNorm φ`. -/
private theorem sqNorm_none_sub_avg_le (φ : QState (W × Option Y)) :
    sqNorm (fun w : W =>
      (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) * φ (w, none) -
      (((1 / (Fintype.card Y : ℝ)) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v)) ≤
    (2 / (Fintype.card Y : ℝ)) * sqNorm φ := by
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hpt : ∀ w : W,
      ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * φ (w, none) -
        (((1 / N) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v)‖ ^ 2 ≤
      (2 / N) * (‖φ (w, none)‖ ^ 2 + ∑ v : Y, ‖φ (w, some v)‖ ^ 2) := by
    intro w
    have hsplit := norm_sub_sq_le_two_mul
      ((((1 / Real.sqrt N) : ℝ) : ℂ) * φ (w, none))
      ((((1 / N) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v))
    have h1 : ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * φ (w, none)‖ ^ 2 =
        (1 / N) * ‖φ (w, none)‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hNpos.le]
    have h2 : ‖(((1 / N) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v)‖ ^ 2 ≤
        (1 / N) * ∑ v : Y, ‖φ (w, some v)‖ ^ 2 := by
      have hnorm : ‖(((1 / N) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v)‖ ^ 2 =
          (1 / N ^ 2) * ‖∑ v : Y, φ (w, some v)‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos),
          mul_pow, div_pow, one_pow]
      have htri : ‖∑ v : Y, φ (w, some v)‖ ^ 2 ≤ (∑ v : Y, ‖φ (w, some v)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ _) 2
      have hcs : (∑ v : Y, ‖φ (w, some v)‖) ^ 2 ≤ N * ∑ v : Y, ‖φ (w, some v)‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y => (1 : ℝ))
          (fun v : Y => ‖φ (w, some v)‖)
        simpa [N] using h
      calc ‖(((1 / N) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v)‖ ^ 2
          = (1 / N ^ 2) * ‖∑ v : Y, φ (w, some v)‖ ^ 2 := hnorm
        _ ≤ (1 / N ^ 2) * (N * ∑ v : Y, ‖φ (w, some v)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (htri.trans hcs) (by positivity)
        _ = (1 / N) * ∑ v : Y, ‖φ (w, some v)‖ ^ 2 := by field_simp
    have hrew : (2 / N) * (‖φ (w, none)‖ ^ 2 + ∑ v : Y, ‖φ (w, some v)‖ ^ 2) =
        2 * ((1 / N) * ‖φ (w, none)‖ ^ 2) + 2 * ((1 / N) * ∑ v : Y, ‖φ (w, some v)‖ ^ 2) := by
      ring
    linarith
  calc sqNorm (fun w : W =>
        (((1 / Real.sqrt N) : ℝ) : ℂ) * φ (w, none) -
        (((1 / N) : ℝ) : ℂ) * ∑ v : Y, φ (w, some v))
      ≤ ∑ w : W, (2 / N) * (‖φ (w, none)‖ ^ 2 + ∑ v : Y, ‖φ (w, some v)‖ ^ 2) :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = (2 / N) * ∑ w : W, (‖φ (w, none)‖ ^ 2 + ∑ v : Y, ‖φ (w, some v)‖ ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 / N) * sqNorm φ := by
        simp only [sqNorm, Fintype.sum_prod_type, Fintype.sum_option]

/-- **Tight Fiberwise Zhandry Enter Bound (`8 * ε`, 2× tighter than `16 * ε`):**
using the orthogonal `none`/`some` norm split, entering `fiberBad B` from `f` vanishing on `B`
places squared norm at most `8 * ε * sqNorm f`! -/
theorem compressedOracleFiber_enter_bound_8 {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u))
    {B : Y → Prop} [DecidablePred B] {ε : ℝ}
    (hB : Cryptix.CertiFRI.Oracle.FractionLE B ε)
    (f : QState (W × Option Y))
    (hf : ∀ w u, B u → f (w, some u) = 0) :
    sqNorm (proj (fiberBad B) (compressedOracleFiber Vx f)) ≤ 8 * ε * sqNorm f := by
  classical
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set SB : Finset Y := Finset.univ.filter B
  have hcardB : (SB.card : ℝ) ≤ ε * N := hB.card_filter_le
  set g := decompFiber f
  set h := stdOracleFiber Vx g
  set k := decompFiber h
  set rf : QState W := fun w =>
    (((1 / Real.sqrt N) : ℝ) : ℂ) * f (w, none) - (((1 / N) : ℝ) : ℂ) * ∑ v : Y, f (w, some v)
  set rh : QState W := fun w =>
    (((1 / Real.sqrt N) : ℝ) : ℂ) * h (w, none) - (((1 / N) : ℝ) : ℂ) * ∑ v : Y, h (w, some v)
  have hsq_rf : sqNorm rf ≤ (2 / N) * sqNorm f := sqNorm_none_sub_avg_le f
  have hsq_h : sqNorm h = sqNorm f := by
    change sqNorm (stdOracleFiber Vx (decompFiber f)) = sqNorm f
    rw [(isUnitary_stdOracleFiber hVx).preserve_sqNorm, isUnitary_decompFiber.preserve_sqNorm]
  have hsq_rh : sqNorm rh ≤ (2 / N) * sqNorm f := by
    rw [← hsq_h]; exact sqNorm_none_sub_avg_le h
  have hslice : ∀ u : Y, B u →
      sqNorm (fun w : W => k (w, some u)) ≤ (8 / N) * sqNorm f := by
    intro u hBu
    have hgu : (fun w' : W => g (w', some u)) = rf := by
      funext w'
      simp only [g, decompFiber, decomp1, hf w' u hBu, rf, N]
      ring
    have hhu : ∀ w : W, h (w, some u) = Vx u rf w := fun w => by
      change Vx u (fun w' => g (w', some u)) w = Vx u rf w
      rw [hgu]
    have hku : ∀ w : W, k (w, some u) = Vx u rf w + rh w := fun w => by
      change decomp1 (fun o => h (w, o)) (some u) = _
      simp only [decomp1, hhu w, rh, N]
      ring
    have hsum_le : sqNorm (fun w : W => k (w, some u)) ≤ 2 * sqNorm (Vx u rf) + 2 * sqNorm rh := by
      calc sqNorm (fun w : W => k (w, some u))
          = ∑ w : W, ‖Vx u rf w + rh w‖ ^ 2 :=
            Finset.sum_congr rfl fun w _ => by dsimp only; rw [hku w]
        _ ≤ ∑ w : W, (2 * ‖Vx u rf w‖ ^ 2 + 2 * ‖rh w‖ ^ 2) :=
            Finset.sum_le_sum fun w _ => norm_add_sq_le_two_mul _ _
        _ = 2 * sqNorm (Vx u rf) + 2 * sqNorm rh := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [(hVx u).preserve_sqNorm] at hsum_le
    have hrew : (8 / N) * sqNorm f = 2 * ((2 / N) * sqNorm f) + 2 * ((2 / N) * sqNorm f) := by
      ring
    linarith
  have hproj : sqNorm (proj (fiberBad B) k) =
      ∑ u ∈ SB, sqNorm (fun w : W => k (w, some u)) := by
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, proj, fiberBad,
      ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hBu : B u
    · simp [hBu]
    · simp [hBu]
  change sqNorm (proj (fiberBad B) k) ≤ 8 * ε * sqNorm f
  rw [hproj]
  calc ∑ u ∈ SB, sqNorm (fun w : W => k (w, some u))
      ≤ ∑ _u ∈ SB, ((8 / N) * sqNorm f) :=
        Finset.sum_le_sum fun u hu => hslice u (Finset.mem_filter.mp hu).2
    _ = (SB.card : ℝ) * ((8 / N) * sqNorm f) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ε * N) * ((8 / N) * sqNorm f) :=
        mul_le_mul_of_nonneg_right hcardB (mul_nonneg (by positivity) (sqNorm_nonneg f))
    _ = 8 * ε * sqNorm f := by field_simp

/-- **Tight General (Non-Monotone) Zhandry Transition-Norm Theorem (`max (8 * ε_enter) (20 * ε_leave)`).** -/
theorem compressedOracle_general_transition_bound_8 {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    {k : ℕ} {ε_enter ε_leave : ℝ} (hεe : 0 ≤ ε_enter) (_hεl : 0 ≤ ε_leave)
    (hEnter : ∀ D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) ε_enter)
    (hLeave : ∀ D x, dbSize D ≤ k → D x = none → Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) ε_leave)
    {ψ : QState (COState (X × W) X Y)}
    (hsupp : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      Real.sqrt (max (8 * ε_enter) (20 * ε_leave)) * normQ ψ := by
  set M : ℝ := max (8 * ε_enter) (20 * ε_leave)
  have hM0 : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ 8 * ε_enter) (le_max_left _ _)
  have hsq : sqNorm (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      M * sqNorm ψ := by
    rw [sqNorm_eq_sum_fibers', sqNorm_eq_sum_fibers' ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D_rest _ => ?_
    set D0 : X → Option Y := extendDB x D_rest none
    let f : QState (W × Option Y) :=
      fun q => proj (fun s : COState (X × W) X Y => ¬ Bad s.2) ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩
    let ψfib : QState (W × Option Y) :=
      fun q => ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩
    have hf_le : sqNorm f ≤ sqNorm ψfib := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hB : Bad (extendDB x D_rest q.2) <;> simp [f, ψfib, proj, hB]
    by_cases hsz : dbSize D0 ≤ k
    · by_cases hBD0 : Bad D0
      · let G : Y → Prop := fun u => ¬ Bad (Function.update D0 x (some u))
        have hG_frac : Cryptix.CertiFRI.Oracle.FractionLE G ε_leave :=
          hLeave D0 x hsz (extendDB_self x D_rest none) hBD0
        have hf0 : ∀ w, f (w, none) = 0 := fun w => by simp [f, proj, D0, hBD0]
        have hfG : ∀ w u, ¬ G u → f (w, some u) = 0 := fun w u hnotG => by
          have hBu : Bad (extendDB x D_rest (some u)) := by
            by_contra hnb
            exact hnotG (by simpa [G, D0, update_extendDB] using hnb)
          simp [f, proj, hBu]
        have hfib_eq :
            (fun p : W × Option Y =>
              proj (fun s : COState (X × W) X Y => Bad s.2)
                (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
                ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
            proj (fiberNotG G) (compressedOracleFiber (V x) f) := by
          funext ⟨w, o⟩
          have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
          dsimp only at hco
          cases o with
          | none => simp only [proj, fiberNotG, ↓reduceIte, hco]; exact ite_eq_left hBD0
          | some u =>
            have hiff : Bad (extendDB x D_rest (some u)) ↔ ¬ G u := by
              simp [G, D0, update_extendDB]
            simp only [proj, fiberNotG, hco, hiff]; rfl
        have htr := compressedOracleFiber_unbad_bound (hV x) hG_frac f hf0 hfG
        rw [hfib_eq]
        exact htr.trans (mul_le_mul (le_max_right _ _) hf_le (sqNorm_nonneg _) hM0)
      · let B : Y → Prop := fun u => Bad (Function.update D0 x (some u))
        have hB_frac : Cryptix.CertiFRI.Oracle.FractionLE B ε_enter :=
          hEnter D0 x hsz (extendDB_self x D_rest none) hBD0
        have hf_vanish : ∀ w u, B u → f (w, some u) = 0 := fun w u hBu => by
          have hBeq : Bad (extendDB x D_rest (some u)) := by
            simpa [B, D0, update_extendDB] using hBu
          simp [f, proj, hBeq]
        have hfib_eq :
            (fun p : W × Option Y =>
              proj (fun s : COState (X × W) X Y => Bad s.2)
                (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
                ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
            proj (fiberBad B) (compressedOracleFiber (V x) f) := by
          funext ⟨w, o⟩
          have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
          dsimp only at hco
          cases o with
          | none => simp only [proj, fiberBad, ↓reduceIte, hco]; exact ite_eq_right hBD0
          | some u =>
            have hiff : Bad (extendDB x D_rest (some u)) ↔ B u := by
              simp [B, D0, update_extendDB]
            simp only [proj, fiberBad, hco, hiff]; rfl
        have htr_sq := compressedOracleFiber_enter_bound_8 (hV x) hB_frac f hf_vanish
        rw [hfib_eq]
        exact htr_sq.trans (mul_le_mul (le_max_left _ _) hf_le (sqNorm_nonneg _) hM0)
    · have hf0 : f = 0 := by
        funext ⟨w, o⟩
        have hψ0 : ψ ⟨⟨x, w⟩, extendDB x D_rest o⟩ = 0 := by
          by_contra hne
          exact hsz ((dbSize_none_le_extend x D_rest o).trans (hsupp _ hne))
        simp [f, proj, hψ0]
      have hlhs0 :
          (fun p : W × Option Y =>
            proj (fun s : COState (X × W) X Y => Bad s.2)
              (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
              ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) = 0 := by
        funext ⟨w, o⟩
        have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
        dsimp only at hco
        simp only [proj, hco]
        change (if Bad (extendDB x D_rest o) then compressedOracleFiber (V x) f (w, o) else 0) = 0
        rw [hf0, (isUnitary_compressedOracleFiber (hV x)).map_zero]; simp
      rw [hlhs0, sqNorm_zero]
      exact mul_nonneg hM0 (sqNorm_nonneg _)
  calc normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ)))
      = Real.sqrt (sqNorm _) := rfl
    _ ≤ Real.sqrt (M * sqNorm ψ) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt M * normQ ψ := Real.sqrt_mul hM0 _

/-- **Young's-Inequality Combined QROM Progress Bound (`8 * ε_enter`, `(65/64) a^2 + 65 b^2`):**
Eliminates the wasteful factor of `4×` in `(2 * 16) = 32` down to `(65 / 64) * 8 = 65 / 8`,
allowing per-round RBR error `(15 / 16) / 2 ^ 259` to achieve exact 128-bit PQ QROM soundness
`≤ (61 / 64) * (N / 2 ^ 128) ^ 2`! -/
theorem compressed_oracle_combined_bound_young
    {D_dig : Type*} [Fintype D_dig] [Nonempty D_dig]
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    {C1h C2h ε_rbr : ℝ} (hC1h : 0 ≤ C1h) (hC2h : 0 ≤ C2h) (hε0 : 0 ≤ ε_rbr)
    (ε_enter ε_leave : ℕ → ℝ)
    (hεe : ∀ k, 0 ≤ ε_enter k) (hεl : ∀ k, 0 ≤ ε_leave k)
    (hEnter : ∀ k D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) (ε_enter k))
    (hLeave : ∀ k D x, dbSize D ≤ k → D x = none → Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) (ε_leave k))
    (hEnter_le : ∀ k, 8 * ε_enter k ≤
      C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (hLeave_le : ∀ k, 20 * ε_leave k ≤
      C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (N : ℕ) :
    measProb (fun s => Bad s.2) (runAlg alg N) ≤
      (65 / 64 : ℝ) * C1h * (N : ℝ) ^ 2 * ε_rbr +
      (65 : ℝ) * C2h * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
  have hDpos : (0 : ℝ) < (Fintype.card D_dig : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℕ → ℝ := fun k =>
    Real.sqrt (C1h * ε_rbr) + Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
  have hStep : ∀ k < N,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        δ k * normQ (liftAdv (alg.advU k) (runAlg alg k)) := by
    intro k _
    rw [hO k]
    have htr := compressedOracle_general_transition_bound_8 hV Bad (k := k) (hεe k) (hεl k)
      (hEnter k) (hLeave k)
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
        (runAlg_compressedOracle_dbSize hV alg hO k))
    have hmax_le : max (8 * ε_enter k) (20 * ε_leave k) ≤
        C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) :=
      max_le (hEnter_le k) (hLeave_le k)
    have hsqrt_le : Real.sqrt (max (8 * ε_enter k) (20 * ε_leave k)) ≤ δ k := by
      have ha : 0 ≤ C1h * ε_rbr := mul_nonneg hC1h hε0
      have hb : 0 ≤ C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) := by positivity
      have hsq : C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) ≤ (δ k) ^ 2 := by
        dsimp only [δ]
        have hcross : 0 ≤ Real.sqrt (C1h * ε_rbr) *
            Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      calc Real.sqrt (max (8 * ε_enter k) (20 * ε_leave k))
          ≤ Real.sqrt ((δ k) ^ 2) := Real.sqrt_le_sqrt (hmax_le.trans hsq)
        _ = δ k := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact htr.trans (mul_le_mul_of_nonneg_right hsqrt_le (normQ_nonneg _))
  have hprog := compressed_oracle_progress_prob alg Bad hEmpty δ N hStep
  have hsplit_sum : ∑ k ∈ Finset.range N, δ k =
      (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) +
      (∑ k ∈ Finset.range N, Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))) :=
    Finset.sum_add_distrib
  have hyoung : ∀ a b : ℝ, (a + b) ^ 2 ≤ (65 / 64 : ℝ) * a ^ 2 + 65 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - 64 * b)]
  have hterm1 : (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) ^ 2 = C1h * (N : ℝ) ^ 2 * ε_rbr := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg hC1h hε0)]
    ring
  have hterm2 := sum_sqrt_succ_sq_le (Ycard := (Fintype.card D_dig : ℝ)) hC2h hDpos N
  calc measProb (fun s => Bad s.2) (runAlg alg N)
      ≤ (∑ k ∈ Finset.range N, δ k) ^ 2 := hprog
    _ ≤ (65 / 64 : ℝ) * (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) ^ 2 +
        65 * (∑ k ∈ Finset.range N,
          Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))) ^ 2 := by
        rw [hsplit_sum]; exact hyoung _ _
    _ ≤ (65 / 64 : ℝ) * (C1h * (N : ℝ) ^ 2 * ε_rbr) +
        65 * (C2h * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ)) :=
        add_le_add (le_of_eq (by rw [hterm1])) (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
    _ = (65 / 64 : ℝ) * C1h * (N : ℝ) ^ 2 * ε_rbr +
        (65 : ℝ) * C2h * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
        ring

end TightEnterAndYoung

set_option maxRecDepth 4000 in
/-- Tight 128-bit PQ arithmetic bound for `ε_rbr = (15 / 16) / 2 ^ 259`:
`(65 / 64) * 8 * N^2 * ((15 / 16) / 2^259) + (65 * 200) * N^3 / |Digest64| ≤ (61 / 64) * (N / 2^128)^2`
for all `N ≤ 2^128` (plus `ErrRec ≤ 1/64` gives `≤ (62 / 64) * (N / 2^128)^2 < 1`!). -/
theorem whir_qrom_128_arith_259 {N : ℕ} (hN : N ≤ 2 ^ 128) :
    (65 / 64 : ℝ) * 8 * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) +
      (65 : ℝ) * 200 * (N : ℝ) ^ 3 / (Fintype.card Digest64 : ℝ) ≤
      (61 / 64 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  rw [card_digest64]
  have hN_r : (N : ℝ) ≤ (2 : ℝ) ^ 128 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hN
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have h256 : (2 : ℝ) ^ 256 = ((2 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]
  have h259 : (2 : ℝ) ^ 259 = 8 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [show (259 : ℕ) = 3 + 256 by decide, pow_add, h256, show (2 : ℝ) ^ 3 = 8 by norm_num]
  have h512 : ((2 ^ 512 : ℕ) : ℝ) = (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← h256, ← pow_add]
  have h128pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have h256pos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  have ht1 : (65 / 64 : ℝ) * 8 * (N : ℝ) ^ 2 * ((15 / 16 : ℝ) / (2 : ℝ) ^ 259) =
      (975 / 1024 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    rw [h259, div_pow]
    generalize (2 : ℝ) ^ 128 = T at h128pos ⊢
    field_simp [h128pos.ne']; ring
  have h13000 : (13000 : ℝ) * (N : ℝ) / (2 : ℝ) ^ 256 ≤ 1 / 1024 := by
    have h1024pos : (0 : ℝ) < (1024 : ℝ) := by norm_num
    rw [div_le_div_iff₀ h256pos h1024pos, one_mul]
    have hmul : (13000 : ℝ) * 1024 ≤ (2 : ℝ) ^ 24 := by norm_num
    have hpow : (2 : ℝ) ^ 24 * (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 256 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 24 + 128 ≤ 256)
    calc (13000 : ℝ) * (N : ℝ) * 1024
        = ((13000 : ℝ) * 1024) * (N : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ 24 * (2 : ℝ) ^ 128 :=
          mul_le_mul hmul hN_r (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ 256 := hpow
  have ht2 : (65 : ℝ) * 200 * (N : ℝ) ^ 3 / ((2 ^ 512 : ℕ) : ℝ) ≤
      (1 / 1024 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    rw [h512, div_pow]
    have hrew : (65 : ℝ) * 200 * (N : ℝ) ^ 3 / ((2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2) =
        ((13000 : ℝ) * (N : ℝ) / (2 : ℝ) ^ 256) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ 128) ^ 2) := by
      generalize (2 : ℝ) ^ 256 = U at h256pos ⊢
      generalize (2 : ℝ) ^ 128 = T at h128pos ⊢
      field_simp [h256pos.ne', h128pos.ne']; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h13000 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (add_le_add (le_of_eq ht1) ht2).trans_eq (by ring)

/-! ### Round-Count-Parameterized Schedule & Oracle (`R ≥ 2`, matching `R = 4` identically!) -/

/-- PoW-coupled squeeze rounds for an `R`-round WHIR ladder (`k = 3`, `ood = 2`):
`{8, 14, ..., 6*(R-1) + 2, 6*R + 1}` (e.g. `R=4: {8,14,20,25}`, `R=5: {8,14,20,26,31}`,
`R=6: {8,14,20,26,32,37}`). -/
def isWhirPowRoundFor (R : ℕ) (r : UInt64) : Bool :=
  (1 ≤ R && r.toNat == 6 * R + 1) || (8 ≤ r.toNat && r.toNat < 6 * R && r.toNat % 6 == 2)

/-- Non-PoW absorb-coupled squeeze rounds for an `R`-round WHIR ladder (`k = 3`, `ood = 2`,
`fln ≤ 9`): setup `{1, 2}`, intermediate `{6*i+3..6*i+6}` for `i < R-1`, final sumcheck
`{6*(R-1)+3..6*(R-1)+5}`, and terminal sumcheck `{6*R+2..6*R+10}`. -/
def isWhirAbsSqzRoundFor (R : ℕ) (r : UInt64) : Bool :=
  (1 ≤ r.toNat && r.toNat ≤ 2) ||
  (3 ≤ r.toNat && r.toNat ≤ 6 * (R - 1) &&
    (r.toNat % 6 == 3 || r.toNat % 6 == 4 || r.toNat % 6 == 5 || r.toNat % 6 == 0)) ||
  (6 * (R - 1) + 3 ≤ r.toNat && r.toNat ≤ 6 * (R - 1) + 5) ||
  (6 * R + 2 ≤ r.toNat && r.toNat ≤ 6 * R + 10)

theorem isWhirPowRoundFor_disjoint_absSqz {R : ℕ} {r : UInt64}
    (habs : isWhirAbsSqzRoundFor R r = true) : isWhirPowRoundFor R r = false := by
  apply Bool.eq_false_iff.mpr
  intro hpow
  unfold isWhirAbsSqzRoundFor at habs
  unfold isWhirPowRoundFor at hpow
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at habs hpow
  omega

theorem isWhirPowRoundFor_four (r : UInt64) : isWhirPowRoundFor 4 r = isWhirPowRound r := by
  unfold isWhirPowRoundFor isWhirPowRound
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (⟨_, h⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · right; apply UInt64.toNat_inj.mp; simpa using h
    · have hcases : r.toNat = 8 ∨ r.toNat = 14 ∨ r.toNat = 20 := by omega
      rcases hcases with h8 | h14 | h20
      · left; left; left; apply UInt64.toNat_inj.mp; exact h8
      · left; left; right; apply UInt64.toNat_inj.mp; exact h14
      · left; right; apply UInt64.toNat_inj.mp; exact h20
  · rintro (((rfl | rfl) | rfl) | rfl) <;> decide

theorem isWhirAbsSqzRoundFor_four (r : UInt64) :
    isWhirAbsSqzRoundFor 4 r = isWhirAbsSqzRound r := by
  unfold isWhirAbsSqzRoundFor isWhirAbsSqzRound
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- **Round-count-parameterized hash-only `WhirHashOracle` backed by `D : WhirQromX → Option WhirQromY`**
(`R = 4` matches `whirOracleOfDb D` identically; supports `R ∈ {4, 5, 6}` and any `R ≥ 2`!). -/
noncomputable def whirOracleOfDbFor (R : ℕ) (D : WhirQromX → Option WhirQromY) : WhirHashOracle :=
  whirOracleOfPreds (isWhirPowRoundFor R) (isWhirAbsSqzRoundFor R) D

theorem whirOracleOfDbFor_four_eq (D : WhirQromX → Option WhirQromY) :
    whirOracleOfDbFor 4 D = whirOracleOfDb D := by
  unfold whirOracleOfDbFor whirOracleOfDb
  rw [funext isWhirPowRoundFor_four, funext isWhirAbsSqzRoundFor_four]

theorem whirOracleOfDbFor_compressPair_some {R : ℕ} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} {y : WhirQromY}
    (hy : D (.compress dom l r) = some y) :
    (whirOracleOfDbFor R D).compressPair dom l r = y 0 := by
  change (match D (.compress dom l r) with | some y => y 0 | none => whirFallbackDigest) = y 0
  rw [hy]

theorem whirOracleOfDbFor_hashBytes_ne_sqz {R : ℕ} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} {y : WhirQromY}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hy : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = some y) :
    (whirOracleOfDbFor R D).hashBytes dom bs = y 0 := by
  have hbeq : (dom == .whirSqueeze) = false := beq_false_of_ne hdom
  unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
  rw [hbeq, ite_eq_right Bool.false_ne_true, dite_eq_left hsz, hy]

theorem whirOracleOfDbFor_hashBytes_sqz_other {R : ℕ} {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} {y : WhirQromY}
    (hrPow : isWhirPowRoundFor R r = false) (hrAbs : isWhirAbsSqzRoundFor R r = false)
    (hctr : ctr.toNat < 24) (hy : D (squeezeBaseKey r st) = some y) :
    (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r st ctr) = y ⟨ctr.toNat, by omega⟩ := by
  unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  rw [dite_eq_left hctr, hrPow, ite_eq_right Bool.false_ne_true, hrAbs,
    ite_eq_right Bool.false_ne_true, hy]

theorem whirOracleOfDbFor_hashBytes_sqz_abs {R : ℕ} {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} {yAbs : WhirQromY}
    (hrAbs : isWhirAbsSqzRoundFor R r = true) (hctr : ctr.toNat < 24)
    (hap : absorbParentYOfDb D r st = some yAbs) :
    (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      yAbs ⟨ctr.toNat + 1, by omega⟩ := by
  have hrPow := isWhirPowRoundFor_disjoint_absSqz hrAbs
  unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  rw [dite_eq_left hctr, hrPow, ite_eq_right Bool.false_ne_true, hrAbs, ite_eq_left rfl, hap]

theorem whirOracleOfDbFor_hashBytes_sqz_pow {R : ℕ} {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} {yPow : WhirQromY}
    (hrPow : isWhirPowRoundFor R r = true) (hctr : ctr.toNat < 24)
    (hpp : powParentOfDb D r st = some yPow) :
    (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
      yPow ⟨ctr.toNat + 1, by omega⟩ := by
  unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only
  rw [dite_eq_left hctr, hrPow, ite_eq_left rfl, hpp]

theorem whirOracleOfDbFor_hashBytes_sqz_ge24 {R : ℕ} {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} (hctr : ¬ ctr.toNat < 24) :
    (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r st ctr) = whirFallbackDigest := by
  unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only; rw [dite_eq_right hctr]

attribute [irreducible] whirOracleOfDbFor

/-- Exact alignment between `whirClimbFold (whirOracleOfDbFor R D)` and `dbExtractMerkleNode`. -/
theorem dbExtractMerkleNode_of_climb_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {root : Digest64} :
    ∀ (path : List Digest64) (idx : Nat) (d : Digest64),
      whirClimbFold (whirOracleOfDbFor R D) idx d path = root →
      (∀ p ∈ whirClimbPairs (whirOracleOfDbFor R D) idx d path,
        (D (.compress .whirNode p.1 p.2)).isSome) →
      dbExtractMerkleNode D root path.length idx = some d := by
  intro path
  induction path with
  | nil =>
    intro idx d hclimb _
    simp only [whirClimbFold] at hclimb
    change some root = some d
    rw [hclimb]
  | cons sib rest ih =>
    intro idx d hclimb hrec
    simp only [whirClimbFold] at hclimb
    by_cases hmod : idx % 2 = 0
    · simp only [hmod, ↓reduceIte] at hclimb
      have hrecPair : (D (.compress .whirNode d sib)).isSome :=
        hrec (d, sib) (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons, true_or])
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrecPair
      have hparEq : (whirOracleOfDbFor R D).compressPair .whirNode d sib = y 0 :=
        whirOracleOfDbFor_compressPair_some hy
      have hih := ih (idx / 2) _ hclimb (fun p hp =>
        hrec p (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons]; exact Or.inr hp))
      rw [List.length_cons]
      change (dbExtractMerkleNode D root rest.length (idx / 2)).bind
          (fun par => dbMerkleChild D par idx) = some d
      rw [hih, Option.bind_some, hparEq]
      unfold dbMerkleChild
      rw [dbPreimage_of_eq hNoCol hy]
      simp only [merkleChildOfOpt, beq_self_eq_true, ↓reduceIte, hmod]
    · simp only [hmod, ↓reduceIte] at hclimb
      have hrecPair : (D (.compress .whirNode sib d)).isSome :=
        hrec (sib, d) (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons, true_or])
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrecPair
      have hparEq : (whirOracleOfDbFor R D).compressPair .whirNode sib d = y 0 :=
        whirOracleOfDbFor_compressPair_some hy
      have hih := ih (idx / 2) _ hclimb (fun p hp =>
        hrec p (by simp only [whirClimbPairs, hmod, ↓reduceIte, List.mem_cons]; exact Or.inr hp))
      rw [List.length_cons]
      change (dbExtractMerkleNode D root rest.length (idx / 2)).bind
          (fun par => dbMerkleChild D par idx) = some d
      rw [hih, Option.bind_some, hparEq]
      unfold dbMerkleChild
      rw [dbPreimage_of_eq hNoCol hy]
      simp only [merkleChildOfOpt, beq_self_eq_true, ↓reduceIte, hmod]

/-- Exact alignment between an accepted `prunedMmcs` opening under `whirOracleOfDbFor R D`
and `dbExtractMerkleLeaf`. -/
theorem dbExtractMerkleLeaf_of_prunedOpening_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze)
    {root : Digest64} {logLeaves : Nat}
    {indices : Array Nat} {openedRows : Array (Array (Array ByteArray))}
    {proof : PrunedPaths Digest64}
    (hacc : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] indices openedRows proof = true)
    {q idx : Nat} {leaf : ByteArray}
    (hi : indices[q]? = some idx) (hr : openedRows[q]? = some #[#[leaf]])
    (hsz : leaf.size ≤ whirMaxHashBytes)
    (hrecLeaf : (D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz))).isSome)
    (hrecNodes : ∀ paths path,
      restorePaths (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
        #[{ width := 1, logHeight := logLeaves }] indices openedRows proof = some paths →
      paths[q]? = some path →
      ∀ p ∈ whirClimbPairs (whirOracleOfDbFor R D) idx
        ((whirOracleOfDbFor R D).hashBytes leafDom leaf) path,
        (D (.compress .whirNode p.1 p.2)).isSome) :
    dbExtractMerkleLeaf D leafDom root logLeaves idx = some leaf := by
  obtain ⟨paths, hrest, hver⟩ := prunedMmcs_accepts hacc
  have hv := hver
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hv
  have hqLt : q < indices.size := (Array.getElem?_eq_some_iff.mp hi).1
  have hop := hv.2 q hqLt
  rw [hi, hr] at hop
  cases hp : paths[q]? with
  | none => simp [hp] at hop
  | some path =>
    simp only [hp] at hop
    obtain ⟨_, hlen, hroot⟩ := Merkle.verifyOpening_eq_true hop
    have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
      simp [Merkle.maxLogHeight]
    have hgd : Merkle.groupDigest (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
        [{ width := 1, logHeight := logLeaves }] [#[leaf]] logLeaves =
        (whirOracleOfDbFor R D).hashBytes leafDom leaf := by
      simp [Merkle.groupDigest, Merkle.groupRows, whirMerkleHasherWith]
    have hlenEq : path.length = logLeaves := by simpa [hmax] using hlen
    have hclimb : whirClimbFold (whirOracleOfDbFor R D) idx
        ((whirOracleOfDbFor R D).hashBytes leafDom leaf) path = root := by
      have hclimbAux : ∀ (p : List Digest64) (h idx' : Nat) (dig : Digest64),
          p.length ≤ h → h ≤ logLeaves →
          Merkle.climb (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
            [{ width := 1, logHeight := logLeaves }] [#[leaf]] h idx' dig p =
          whirClimbFold (whirOracleOfDbFor R D) idx' dig p := by
        intro p
        induction p with
        | nil => intros; rfl
        | cons sib rest ih =>
          intro h idx' dig hpl hle
          have hlt : h - 1 < logLeaves := by simp at hpl; omega
          have hhf : Merkle.hasHeight [{ width := 1, logHeight := logLeaves }] (h - 1) = false := by
            simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
          simp only [Merkle.climb, Merkle.inject, hhf, Bool.false_eq_true, ↓reduceIte,
            Merkle.parent, whirMerkleHasherWith, whirClimbFold]
          split_ifs
          · exact ih (h - 1) (idx' / 2) _ (by simp at hpl; omega) (by omega)
          · exact ih (h - 1) (idx' / 2) _ (by simp at hpl; omega) (by omega)
      have h1 : Merkle.climb (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
          [{ width := 1, logHeight := logLeaves }] [#[leaf]] logLeaves idx
          ((whirOracleOfDbFor R D).hashBytes leafDom leaf) path = root := by
        simpa [hmax, hgd] using hroot
      rw [hclimbAux path logLeaves idx _ hlenEq.le le_rfl] at h1
      exact h1
    have hnode := dbExtractMerkleNode_of_climb_for (R := R) hNoCol path idx _ hclimb
      (hrecNodes paths path hrest hp)
    rw [hlenEq] at hnode
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hrecLeaf
    have hdig : (whirOracleOfDbFor R D).hashBytes leafDom leaf = y 0 :=
      whirOracleOfDbFor_hashBytes_ne_sqz hdom hsz hy
    unfold dbExtractMerkleLeaf
    rw [hnode, Option.bind_some, hdig, dbPreimage_of_eq hNoCol hy]
    simp only [merkleLeafOfOpt, beq_self_eq_true, ↓reduceIte, BoundedBytes.toByteArray_ofByteArray]

end Cryptix.CertiWHIR.Qrom
