import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonLogup
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonStark

/-!
# Single-Shard (`S = 1`) Johnson-Regime STARK Soundness + LogUp Balance over `GoldilocksExt3`

Concrete 128-bit instantiation of the single-shard (`S = 1`, `B.shards = 1`, arbitrary #circuits
and #heights via pullback) Johnson-regime (`2 ^ (-lb) < θ ^ 2`, no unique-decoding radius!) STARK
soundness **including global LogUp balance** (`SingleShardSoundJ`) over `GoldilocksExt3`
(`Fp3Model`, `|K| = p ^ 3 ≈ 2 ^ 192`):

* **Joint tensor PCS `RbrSound` (`(3 / 4) / 2 ^ 128`, 100% unconditional via `curveListCA_fp3`)**:
  - `rbrSound_pcsTensorJoint_johnson_v6_569_1024_full` (`v6`, `lb = 2`, `q ≥ 128`, `pow = 20`, `θ = 569 / 1024`)
  - `rbrSound_pcsTensorJoint_johnson_v6_full` (`v6`, `lb = 2`, `q ≥ 128`, `pow = 20`, `θ = 71 / 128`)
  - `rbrSound_pcsTensorMultiJoint_compact400KBBalanced_full` (`EP1`, `lb = 4`, `q = 58`, `pow = 28`, `θ = 77 / 256`)
  - `rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_full` (`EP1`, `lb = 4`, `q = 55`, `pow = 30`, `θ = 37 / 128`)
* **Numeric round bound (`roundErrJ1_le_128`)**: every round error (including Round 0 `β` and
  Round 1 `γ` LogUp Schwartz–Zippel bounds multiplied only by the single-shard Johnson list
  bound `L` — zero `L ^ (#circuits · S)` blowup!) is at most `(3 / 4) / 2 ^ 128`.
* **Concrete `c = 3 / 2` sponge ROM & literal `Digest64` `≤ N / 2 ^ 128` STARK + LogUp Balance
  theorems**:
  - `soundness_verifyBatchTensorPrunedSpongeJ1_v6_569` + `_digest64`
  - `soundness_verifyBatchTensorPrunedSpongeJ1_v6_71` + `_digest64`
  - `soundness_verifyTensorPrunedSpongeJ1_v6_569` + `_digest64`
  - `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced` + `_digest64`
  - `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk` + `_digest64`
  - `soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced` + `_digest64`
  - `soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk` + `_digest64`
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-! ## 1. Joint Tensor PCS `RbrSound` (`doomedTensorJoint` & `doomedTensorMultiJoint`) -/

section JointPcsGeneric

private theorem geom_half_sum_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h : ∀ k, (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h n]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private theorem two_pow_sub_eq_half_pow_mul {H j : ℕ} (hj : j ≤ H) :
    ((2 ^ (H - j) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H := by
  have h1 : (2 : ℝ) ^ (H - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ H := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  push_cast
  calc (2 : ℝ) ^ (H - j) = (2 : ℝ) ^ (H - j) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) := by rw [h2, mul_one]
    _ = (1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ (H - j) * (2 : ℝ) ^ j) := by ring
    _ = (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H := by rw [h1]

private theorem two_pow_sub_le_half_pow_mul {H c j : ℕ} (hjc : j ≤ c) (hcH : c ≤ H) :
    ((2 ^ (H - c) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H := by
  calc ((2 ^ (H - c) : ℕ) : ℝ) ≤ ((2 ^ (H - j) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left hjc H)
    _ = (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H := two_pow_sub_eq_half_pow_mul (hjc.trans hcH)

private theorem le_cumLogArity_of_pos (arities : List ℕ) (hpos : ∀ a ∈ arities, 0 < a)
    {j : ℕ} (hj : j ≤ arities.length) : j ≤ cumLogArity arities j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [cumLogArity_succ arities hj]
    have ha : 0 < arities[j] := hpos _ (List.getElem_mem hj)
    have hih := ih (Nat.le_of_succ_le hj)
    omega

/-- Unconditional logarithmic-scaling Johnson-regime `RbrSound` for **joint-agreement** binary
tensor-batched FRI (`doomedTensorJoint`), using the geometric sum
`∑_{j ≤ R} 2 ^ (-j) · ε₀ ≤ 2 · ε₀` on Round 0 (`GoodTensorBatching` across all levels). -/
theorem rbrSound_pcsTensorJoint_johnson_log_of_curveListCA {F EF K : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
    [Fintype K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
    (wf : WellFormed m params shape)
    {T : ℕ → ℕ → ℕ → ℕ → ℕ} (hca : CurveListCA K T)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ params.logBlowup < θ ^ 2)
    {cT : ℝ} (hcT0 : 0 ≤ cT)
    (hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (T (2 ^ (logMaxHeight params.logBlowup shape - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈θ * (2 : ℝ) ^ (logMaxHeight params.logBlowup shape - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ j * cT))
    (hKM : (cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
          (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) + 1) *
      (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤ Fintype.card K)
    {εmax : ℝ}
    (hα : 2 *
        (((tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
          (cT + 2 * ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
              (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
            ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
          Fintype.card K) ≤ εmax)
    (hβ : (2 * cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        Fintype.card K / 2 ^ params.commitPowBits ≤ εmax)
    (hq : θ ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) :
    let P := modelParams m params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensorJoint P.ldt P.shift (tensorCoord params shape) θ P.queries))
      (fun _ => εmax) := by
  intro P
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight params.logBlowup shape
  have hn : P.n = P.rounds + params.logBlowup + params.logFinalPolyLen := by
    show logMaxHeight params.logBlowup shape =
      numRounds params shape + params.logBlowup + params.logFinalPolyLen
    unfold numRounds FriParams.logFinalHeight at *
    omega
  have hfinal : P.finalDegree = 2 ^ params.logFinalPolyLen := rfl
  let ρ : ℝ := (1 / 2 : ℝ) ^ params.logBlowup
  let LJ : ℝ := (θ - ρ) / (θ ^ 2 - ρ)
  have hLJ_nn : 0 ≤ LJ := by
    have hsq : θ ^ 2 ≤ θ := by nlinarith
    exact div_nonneg (by linarith) (sub_pos.mpr hgap).le
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hcard_dom : ∀ j ≤ P.rounds, (twoAdicDomain P.ω P.n j).card = 2 ^ (P.n - j) := fun j hj =>
    card_twoAdicDomain P.prim (hj.trans P.rounds_le)
  have hdeg_le : ∀ j ≤ P.rounds,
      ((2 ^ (P.rounds - j) * P.finalDegree : ℕ) : ℝ) ≤
        ρ * ((twoAdicDomain P.ω P.n j).card : ℝ) := by
    intro j hj
    have hcard := Compose.card_twoAdicDomain_eq_mul_degree hn P.prim hj
    have hinv : (2 : ℝ) ^ params.logBlowup * ρ = 1 := by
      dsimp only [ρ]; rw [← mul_pow]; norm_num
    refine le_of_eq ?_
    rw [hcard, hfinal]; push_cast
    linear_combination -((2 : ℝ) ^ (P.rounds - j) * (2 : ℝ) ^ params.logFinalPolyLen) * hinv
  let εbatch : ℕ → ℝ := fun j =>
    ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
      (((1 / 2 : ℝ) ^ j * cT + 2 * LJ * ((1 - θ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n))) /
        Fintype.card K)
  have hmca : ∀ j ≤ P.rounds,
      Tensor2DMCA ((twoAdicDomain P.ω P.n j).image (P.shift * ·))
        (2 ^ (P.rounds - j) * P.finalDegree) W Mopen θ (εbatch j) := by
    intro j hj
    have hcard_img : ((twoAdicDomain P.ω P.n j).image (P.shift * ·)).card = 2 ^ (P.n - j) := by
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ P.shift_ne)]
      exact hcard_dom j hj
    have hne : ((twoAdicDomain P.ω P.n j).image (P.shift * ·)).Nonempty :=
      Finset.card_pos.mp (by rw [hcard_img]; exact pow_pos two_pos _)
    have hcard_le : (((twoAdicDomain P.ω P.n j).image (P.shift * ·)).card : ℝ) ≤
        (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n := by
      rw [hcard_img]
      exact le_of_eq (two_pow_sub_eq_half_pow_mul (hj.trans P.rounds_le))
    have hd_img : ((2 ^ (P.rounds - j) * P.finalDegree : ℕ) : ℝ) ≤
        ρ * (((twoAdicDomain P.ω P.n j).image (P.shift * ·)).card : ℝ) := by
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ P.shift_ne)]
      exact hdeg_le j hj
    have hTj : (T ((twoAdicDomain P.ω P.n j).image (P.shift * ·)).card
        (2 ^ (P.rounds - j) * P.finalDegree)
        ⌈θ * (((twoAdicDomain P.ω P.n j).image (P.shift * ·)).card : ℝ)⌉₊ 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ j * cT := by
      rw [hcard_img, hfinal]
      push_cast
      have h := hT j 2 hj le_rfl
      norm_num at h
      simpa [P, modelParams] using h
    have hhalf_le : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hKM_j : ((1 / 2 : ℝ) ^ j * cT + LJ * ((1 - θ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n)) + 1) *
        (2 : ℝ) ^ (tensorNumChallenges W + tensorNumChallenges Mopen) ≤ Fintype.card K := by
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hKM
      have hc1 : (1 / 2 : ℝ) ^ j * cT ≤ cT := by
        simpa using mul_le_mul_of_nonneg_right hhalf_le hcT0
      have hc2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n ≤ (2 : ℝ) ^ P.n := by
        simpa using mul_le_mul_of_nonneg_right hhalf_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ P.n)
      have hc3 : LJ * ((1 - θ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n)) ≤
          LJ * ((1 - θ) * (2 : ℝ) ^ P.n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 h1θ) hLJ_nn
      have hPn : P.n = logMaxHeight params.logBlowup shape := rfl
      rw [hPn] at hc3 ⊢
      dsimp only [LJ, ρ] at hc3 ⊢
      linarith
    exact tensor2DMCA_johnson_of_curveListCA_of_card_le hca _ hne _ W Mopen
      hθ0 hθ1 hd_img hgap hTj hcard_le hKM_j
  let εβ_val : ℝ := (2 * cT + LJ * ((1 - θ) * (2 : ℝ) ^ P.n)) / Fintype.card K
  have hstep : ∀ i < P.rounds,
      StepMCA (twoAdicDomain P.ω P.n i) (twoAdicDomain P.ω P.n (i + 1))
        (2 ^ (P.rounds - (i + 1)) * P.finalDegree) θ εβ_val := by
    intro i hi
    have hi1 : i + 1 ≤ P.rounds := hi
    have hn1 : 1 ≤ P.n := by have := P.rounds_le; omega
    have hcard_i1 : (twoAdicDomain P.ω P.n (i + 1)).card = 2 ^ (P.n - (i + 1)) :=
      hcard_dom (i + 1) hi1
    have hcard_le : ((twoAdicDomain P.ω P.n (i + 1)).card : ℝ) ≤ (2 : ℝ) ^ (P.n - 1) := by
      rw [hcard_i1]
      exact_mod_cast Nat.pow_le_pow_right two_pos (by omega)
    have hTi : (T (twoAdicDomain P.ω P.n (i + 1)).card
        (2 ^ (P.rounds - (i + 1)) * P.finalDegree)
        ⌈θ * ((twoAdicDomain P.ω P.n (i + 1)).card : ℝ)⌉₊ 3 : ℝ) ≤ 2 * cT := by
      rw [hcard_i1, hfinal]
      push_cast
      have h := hT (i + 1) 3 hi1 (by omega)
      norm_num at h
      have hhalf_le : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmul : 2 * ((1 / 2 : ℝ) ^ (i + 1) * cT) ≤ 2 * cT :=
        mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hhalf_le hcT0)
          (by norm_num)
      exact h.trans hmul
    have hst := stepMCA_of_curveListCA_of_card_le hca (P.ldt.step i hi)
      (2 ^ (P.rounds - (i + 1)) * P.finalDegree)
      hθ0 hθ1 (hdeg_le (i + 1) hi1) hgap (by positivity) hTi hcard_le
    have h2pow : 2 * (2 : ℝ) ^ (P.n - 1) = (2 : ℝ) ^ P.n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    have heq : (2 * cT + 2 * (LJ * ((1 - θ) * (2 : ℝ) ^ (P.n - 1)))) / Fintype.card K = εβ_val := by
      dsimp only [εβ_val]
      have : 2 * (LJ * ((1 - θ) * (2 : ℝ) ^ (P.n - 1))) =
          LJ * ((1 - θ) * (2 * (2 : ℝ) ^ (P.n - 1))) := by ring
      rw [this, h2pow]
    rwa [heq] at hst
  have hrbr := rbrSound_grind_tensorJoint P.ldt P.shift_ne (tensorCoord params shape)
    (fun j _ => tensorCoord_injective params shape j) hθ0.le P.queries (powBits params shape)
    hmca hstep
  intro i hi t msg hd
  refine (hrbr i hi t msg hd).mono_right ?_
  beta_reduce
  rcases i with _ | k
  · rw [powBits_zero, pow_zero, div_one, roundErrorTensor_zero]
    have hterm : ∀ j, εbatch j = (1 / 2 : ℝ) ^ j *
        (((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
          (cT + 2 * LJ * ((1 - θ) * (2 : ℝ) ^ P.n)) / Fintype.card K) := fun j => by
      dsimp only [εbatch]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    have hbase_nn : 0 ≤ ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
        (cT + 2 * LJ * ((1 - θ) * (2 : ℝ) ^ P.n)) / Fintype.card K := by
      positivity
    exact (mul_le_mul_of_nonneg_right (geom_half_sum_le_two _) hbase_nn).trans hα
  · rcases Nat.lt_or_ge k P.ldt.rounds with hk | hk
    · rw [powBits_succ_of_lt params shape hk, roundErrorTensor_succ_of_lt hk]
      exact hβ
    · obtain rfl : k = numRounds params shape := by
        have hR : P.ldt.rounds = numRounds params shape := rfl
        have hR' : P.rounds = numRounds params shape := rfl
        omega
      rw [powBits_last, roundErrorTensor_succ_of_not_lt (Nat.not_lt.mpr hk)]
      exact hq

/-- Unconditional logarithmic-scaling Johnson-regime `RbrSound` for **joint-agreement** multi-arity
tensor-batched FRI (`doomedTensorMultiJoint`), using the geometric sum `∑_{j ≤ R} 2 ^ (-j) · ε₀ ≤ 2 · ε₀`
on Round 0 (since `∀ a ∈ arities, 0 < a` implies `j ≤ cumLogArity arities j`). -/
theorem rbrSound_pcsTensorMultiJoint_johnson_log_of_curveListCA {F EF K : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
    [Fintype K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (wf : WellFormed m params shape) (hpos : ∀ a ∈ arities, 0 < a)
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    {T : ℕ → ℕ → ℕ → ℕ → ℕ} (hca : CurveListCA K T)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    {θ cT : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ params.logBlowup < θ ^ 2)
    (hcT0 : 0 ≤ cT)
    (hT_batch : ∀ j ≤ arities.length,
      (T (2 ^ (logMaxHeight params.logBlowup shape - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈θ * (2 : ℝ) ^ (logMaxHeight params.logBlowup shape - cumLogArity arities j)⌉₊ 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ j * cT)
    (hT_fold : ∀ i < arities.length,
      (T (2 ^ (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈θ * (2 : ℝ) ^ (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℝ) ≤ cT)
    (hKM : (cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
          (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) + 1) *
      (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤ Fintype.card K)
    {εmax : ℝ}
    (hα : 2 *
        (((tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
          (cT + 2 * ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
              (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
            ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) / Fintype.card K) ≤ εmax)
    (hβ : (cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        Fintype.card K / 2 ^ params.commitPowBits ≤ εmax)
    (hq : θ ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) :
    let P := modelParamsMulti m params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift (tensorCoordMulti params shape arities)
          θ P.queries))
      (fun _ => εmax) := by
  intro P
  set ρ : ℝ := (1 / 2 : ℝ) ^ params.logBlowup
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight params.logBlowup shape
  have hcard_mul : ∀ j ≤ P.rounds,
      (P.ldt.domain j).card = 2 ^ params.logBlowup * P.ldt.degree j := fun j _ => by
    rw [Compiled.MultiParams.ldt_domain, Compiled.MultiParams.ldt_degree,
      card_twoAdicDomain P.prim (P.cum_le_n j)]
    show 2 ^ (P.n - P.cum j) =
      2 ^ params.logBlowup * (2 ^ (arities.sum - P.cum j) * 2 ^ params.logFinalPolyLen)
    have hcle : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    rw [← pow_add, ← pow_add]
    congr 1
    show logMaxHeight params.logBlowup shape - cumLogArity arities j =
      params.logBlowup + (arities.sum - cumLogArity arities j + params.logFinalPolyLen)
    unfold FriParams.logFinalHeight at hsum_eq
    omega
  have hrate : ∀ j ≤ P.rounds, (P.ldt.degree j : ℝ) ≤ ρ * (P.ldt.domain j).card := fun j hj => by
    have hinv : (2 : ℝ) ^ params.logBlowup * ρ = 1 := by
      dsimp only [ρ]; rw [← mul_pow]; norm_num
    rw [hcard_mul j hj]; push_cast
    have : ρ * ((2 : ℝ) ^ params.logBlowup * (P.ldt.degree j : ℝ)) = (P.ldt.degree j : ℝ) := by
      linear_combination (P.ldt.degree j : ℝ) * hinv
    exact le_of_eq this.symm
  have hLJ_nn : 0 ≤ (θ - ρ) / (θ ^ 2 - ρ) := by
    have hnum : 0 ≤ θ - ρ := by nlinarith
    have hden : 0 < θ ^ 2 - ρ := sub_pos.mpr hgap
    exact div_nonneg hnum hden.le
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hcard_le : ∀ j ≤ P.rounds, ((P.ldt.domain j).card : ℝ) ≤ (2 : ℝ) ^ P.n := fun j _ => by
    rw [Compiled.MultiParams.ldt_domain, card_twoAdicDomain P.prim (P.cum_le_n j)]
    exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.sub_le P.n (P.cum j))
  let εLine : ℝ := (cT + ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * (2 : ℝ) ^ P.n)) / Fintype.card K
  let εBatch : ℕ → ℝ := fun j =>
    ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
      (((1 / 2 : ℝ) ^ j * cT +
        2 * ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n))) /
        Fintype.card K)
  have hmca : ∀ j ≤ P.rounds,
      Tensor2DMCA ((P.ldt.domain j).image (P.shift * ·)) (P.ldt.degree j) W Mopen θ (εBatch j) := by
    intro j hj
    have hcard_img : ((P.ldt.domain j).image (P.shift * ·)).card = 2 ^ (P.n - P.cum j) := by
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ P.shift_ne),
        Compiled.MultiParams.ldt_domain, card_twoAdicDomain P.prim (P.cum_le_n j)]
    have hne : ((P.ldt.domain j).image (P.shift * ·)).Nonempty :=
      Finset.card_pos.mp (by rw [hcard_img]; exact pow_pos two_pos _)
    have hcard_img_le : (((P.ldt.domain j).image (P.shift * ·)).card : ℝ) ≤
        (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n := by
      rw [hcard_img]
      exact two_pow_sub_le_half_pow_mul (le_cumLogArity_of_pos arities hpos hj) (P.cum_le_n j)
    have hdeg_img : (P.ldt.degree j : ℝ) ≤ ρ * ((P.ldt.domain j).image (P.shift * ·)).card := by
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ P.shift_ne)]
      exact hrate j hj
    have hTj : (T ((P.ldt.domain j).image (P.shift * ·)).card (P.ldt.degree j)
        ⌈θ * (((P.ldt.domain j).image (P.shift * ·)).card : ℝ)⌉₊ 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ j * cT := by
      rw [hcard_img]
      have hcast : ((2 ^ (P.n - P.cum j) : ℕ) : ℝ) = (2 : ℝ) ^ (P.n - P.cum j) := by push_cast; rfl
      rw [hcast]
      exact hT_batch j hj
    have hhalf_le : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hKM_j : ((1 / 2 : ℝ) ^ j * cT +
          ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n)) + 1) *
        (2 : ℝ) ^ (tensorNumChallenges W + tensorNumChallenges Mopen) ≤ Fintype.card K := by
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hKM
      have hc1 : (1 / 2 : ℝ) ^ j * cT ≤ cT := by
        simpa using mul_le_mul_of_nonneg_right hhalf_le hcT0
      have hc2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n ≤ (2 : ℝ) ^ P.n := by
        simpa using mul_le_mul_of_nonneg_right hhalf_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ P.n)
      have hc3 : ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ P.n)) ≤
          ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * (2 : ℝ) ^ P.n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 h1θ) hLJ_nn
      have hPn : P.n = logMaxHeight params.logBlowup shape := rfl
      rw [hPn] at hc3 ⊢
      linarith
    exact tensor2DMCA_johnson_of_curveListCA_of_card_le hca _ hne _ W Mopen
      hθ0 hθ1 hdeg_img hgap hTj hcard_img_le hKM_j
  have hstep : ∀ i < P.rounds,
      StepMCAArity (2 ^ P.ldt.logArity i) (P.ldt.zeta i) (P.ldt.domain i) (P.ldt.domain (i + 1))
        (P.ldt.degree (i + 1)) θ εLine := by
    intro i hi
    have hps : PowStep (2 ^ P.logArity i) (P.ldt.zeta i) (P.ldt.domain i)
        (P.ldt.domain (i + 1)) := by
      rw [Compiled.MultiParams.ldt_domain, Compiled.MultiParams.ldt_domain,
        Compiled.MultiParams.ldt_zeta, P.cum_succ hi]
      exact powStep_twoAdicDomain P.prim (P.logArity_pos hi) (P.cum_succ hi ▸ P.cum_le_n (i + 1))
    have hcard_dst : (P.ldt.domain (i + 1)).card = 2 ^ (P.n - P.cum (i + 1)) := by
      rw [Compiled.MultiParams.ldt_domain, card_twoAdicDomain P.prim (P.cum_le_n (i + 1))]
    have hi_ar : i < arities.length := hi
    have ha_eq : arities.getD i 1 = P.logArity i := by
      simp only [P, modelParamsMulti, Compiled.MultiParams.logArity,
        List.getD_eq_getElem _ _ hi_ar]
    have hTi : (T (P.ldt.domain (i + 1)).card (P.ldt.degree (i + 1))
        ⌈θ * ((P.ldt.domain (i + 1)).card : ℝ)⌉₊ (2 ^ P.logArity i + 1) : ℝ) ≤ cT := by
      rw [hcard_dst, ← ha_eq]
      have hcast : ((2 ^ (P.n - P.cum (i + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (P.n - P.cum (i + 1)) := by
        push_cast; rfl
      rw [hcast]
      exact hT_fold i hi_ar
    have hbase := stepMCAArity_of_curveListCA_rel hca hps (P.ldt.degree (i + 1)) hθ0 hθ1
      (hrate (i + 1) hi) hgap hcT0 hTi
    intro ro f
    obtain ⟨bad, hbad, hgood⟩ := hbase ro f
    refine ⟨bad, hbad.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcard_le i hi.le) (sub_nonneg.mpr hθ1)) hLJ_nn))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)), hgood⟩
  have hrbr := rbrSound_grind_tensorMultiJoint P.ldt P.shift_ne (tensorCoordMulti params shape arities)
    (fun j _ => tensorCoordMulti_injective params shape arities j) hθ0.le P.queries
    (powBitsMulti params arities) hmca hstep
  intro i hi t msg hd
  refine (hrbr i hi t msg hd).mono_right ?_
  beta_reduce
  rcases i with _ | k
  · rw [powBitsMulti_zero, pow_zero, div_one, roundErrorTensor_zero]
    have hterm : ∀ j, εBatch j = (1 / 2 : ℝ) ^ j *
        (((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
          (cT + 2 * ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * (2 : ℝ) ^ P.n)) / Fintype.card K) :=
      fun j => by dsimp only [εBatch]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    have hbase_nn : 0 ≤ ((tensorNumChallenges W + tensorNumChallenges Mopen : ℕ) : ℝ) *
        (cT + 2 * ((θ - ρ) / (θ ^ 2 - ρ)) * ((1 - θ) * (2 : ℝ) ^ P.n)) / Fintype.card K := by
      positivity
    exact (mul_le_mul_of_nonneg_right (geom_half_sum_le_two _) hbase_nn).trans hα
  · rcases Nat.lt_or_ge k P.ldt.rounds with hk | hk
    · rw [powBitsMulti_succ_of_lt params arities hk, roundErrorTensor_succ_of_lt hk]
      exact hβ
    · obtain rfl : k = arities.length := by
        have hR : P.ldt.rounds = arities.length := rfl
        have hR' : P.rounds = arities.length := rfl
        omega
      rw [powBitsMulti_last, roundErrorTensor_succ_of_not_lt (Nat.not_lt.mpr hk)]
      exact hq

end JointPcsGeneric

/-! ## 2. Concrete `GoldilocksExt3` Joint Tensor PCS `RbrSound` (`(3 / 4) / 2 ^ 128`) -/

section JointPcsGoldilocks

private theorem rbrSound_pcsTensorJoint_johnson_log_of_profile
    (lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ) (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : (2 * q ^ 2 * p * 2 ^ lb + q ^ 3 + 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ 128 * 2 * Kmax *
      (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3)
    (hβ_exact : 4 * 2 ^ 128 *
      (2 * curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * LJ_ub) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensorJoint P.ldt P.shift (tensorCoord params shape) ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  intro wf P
  set H := logMaxHeight params.logBlowup shape
  set B : ℕ := 2 ^ lb
  have hB2 : 2 ≤ B := calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ lb := Nat.pow_le_pow_right two_pos hlb
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
    simp at hgap_nat
  have hθ0 : (0 : ℝ) < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hq_pos)
  have hθ1 : (p : ℝ) / q ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hq_pos)]; exact_mod_cast hpq
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((p : ℝ) / q) ^ 2 := by
    rw [hbl, div_pow, one_pow, div_pow]
    have hgap_r : ((q : ℝ) ^ 2) < (2 : ℝ) ^ lb * (p : ℝ) ^ 2 := by exact_mod_cast hgap_nat
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((p : ℝ) ^ 2)]
    exact hgap_r
  set Cd := curveListRatioBound B Rmax Lmax
  set cT : ℝ := ((Cd : ℝ) / (B : ℝ)) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (CurveListCAProof.curveListThreshold (2 ^ (H - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ j * cT) := by
    intro j k hj hk2
    set nj : ℕ := 2 ^ (H - j)
    set dj : ℕ := 2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen
    set Aj : ℕ := ⌈((p : ℝ) / q) * (nj : ℝ)⌉₊
    have hH_eq : H = numRounds params shape + lb + params.logFinalPolyLen := by
      unfold numRounds
      unfold FriParams.logFinalHeight at hheight ⊢
      dsimp only [H] at hheight ⊢; rw [hbl] at hheight ⊢; omega
    have hnj_eq : nj = B * dj := by
      dsimp only [nj, dj, B]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hdj_pos : 1 ≤ dj := Nat.mul_pos (pow_pos two_pos _) (pow_pos two_pos _)
    have hnj_pos : 0 < nj := pow_pos two_pos _
    have hprod_pos : (0 : ℝ) < ((p : ℝ) / q) * (nj : ℝ) :=
      mul_pos hθ0 (Nat.cast_pos.mpr hnj_pos)
    have hAj_pos : 1 ≤ Aj := Nat.ceil_pos.mpr hprod_pos
    have hAj_le : Aj ≤ nj := by
      apply Nat.ceil_le.mpr
      calc ((p : ℝ) / q) * (nj : ℝ) ≤ 1 * (nj : ℝ) :=
            mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
        _ = (nj : ℝ) := one_mul _
    have hAj_lo : p * nj ≤ q * Aj := by
      have h1 : ((p : ℝ) / q) * (nj : ℝ) ≤ (Aj : ℝ) := Nat.le_ceil _
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (p : ℝ) * (nj : ℝ) ≤ (q : ℝ) * (Aj : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hq_r.le
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hAj_hi : q * (Aj - 1) < p * nj := by
      have h1 : (Aj : ℝ) < ((p : ℝ) / q) * (nj : ℝ) + 1 := Nat.ceil_lt_add_one hprod_pos.le
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (q : ℝ) * ((Aj - 1 : ℕ) : ℝ) < (p : ℝ) * (nj : ℝ) := by
        rw [Nat.cast_sub hAj_pos, Nat.cast_one]
        have hsub : (Aj : ℝ) - 1 < ((p : ℝ) / q) * (nj : ℝ) := by linarith
        have := mul_lt_mul_of_pos_left hsub hq_r
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff nj dj Aj k hk2
    have hnat2 := curveListCoeff_le_of_ratio hdj_pos hB2 hnj_eq hq_pos hgap_nat
      hAj_lo hAj_hi hAj_le hAj_pos hR hL
    have hnat3 : CurveListCAProof.curveListThreshold nj dj Aj k ≤ (k - 1) * (Cd * dj) :=
      hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
    have hcast : (CurveListCAProof.curveListThreshold nj dj Aj k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((Cd : ℝ) * (dj : ℝ)) := by exact_mod_cast hnat3
    have hBdj : (B : ℝ) * (dj : ℝ) = (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H := by
      have h1 : ((B * dj : ℕ) : ℝ) = ((2 ^ (H - j) : ℕ) : ℝ) := by rw [← hnj_eq]
      rw [Nat.cast_mul] at h1
      exact h1.trans (two_pow_sub_eq_half_pow_mul (by omega))
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    have hCdj : (Cd : ℝ) * (dj : ℝ) ≤ (1 / 2 : ℝ) ^ j * cT := by
      dsimp only [cT]
      have : (1 / 2 : ℝ) ^ j * ((Cd : ℝ) / (B : ℝ) * (2 : ℝ) ^ H) =
          (Cd : ℝ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H) / (B : ℝ) := by ring
      rw [this, le_div_iff₀ hBpos]
      exact le_of_eq (by rw [← hBdj]; ring)
    have hnj_cast : ((nj : ℕ) : ℝ) = (2 : ℝ) ^ (H - j) := by dsimp only [nj]; push_cast; rfl
    rw [← hnj_cast]
    exact hcast.trans (mul_le_mul_of_nonneg_left hCdj (Nat.cast_nonneg _))
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hcardK : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hLJ' : (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ Hmax := by exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
    (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
    Fintype.card Fp3Model := by
    rw [hcardK]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ Hmax := by exact_mod_cast Nat.one_le_pow Hmax 2 two_pos
    have hpowK : (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (2 : ℝ) ^ Kmax := by exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hbase_nn : 0 ≤ ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) hBpos.le
    have hsum1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ) + 1 := by field_simp [hBpos.ne']; ring
      have hsumH : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H + 1 := by dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax :=
        mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) (Nat.cast_nonneg _))
      rw [hdiv]; linarith
    have hprod1 : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
        (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
      calc _ ≤ ((((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
            (2 : ℝ) ^ Kmax :=
            mul_le_mul hsum1 hpowK (by positivity) (mul_nonneg hbase_nn (by positivity))
        _ = (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
            rw [mul_assoc, pow_add]
    refine hprod1.trans ?_
    have hKM_r : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) * (2 : ℝ) ^ (Hmax + Kmax) ≤
        (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hKM_exact
    rw [div_mul_eq_mul_div, div_le_iff₀ hBpos, mul_comm ((Goldilocks.order : ℝ) ^ 3)]
    exact hKM_r
  have hεα : 2 *
      (((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
        Fintype.card Fp3Model) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
    rw [hcardK]
    have hcomb2 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h2LJ : 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ 2 * (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      have h1 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by dsimp only [cT]; linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H
        (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    have hk_r : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) ≤
        (Kmax : ℝ) := by exact_mod_cast hk
    have hcoeff_nn : 0 ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
      mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
        hBpos.le) (by positivity)
    have hnum : 2 *
        (((tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
          (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
              (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
            ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H))) ≤
        2 * ((Kmax : ℝ) *
          ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) := by
      have hinner : ((tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
          (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
              (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
            ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) ≤
          (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
        calc _ ≤ ((tensorNumChallenges (maxWidth shape) +
                tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
              ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
              mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
          _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
              mul_le_mul_of_nonneg_right hk_r hcoeff_nn
      exact mul_le_mul_of_nonneg_left hinner (by norm_num)
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 128 * 2 * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        (2 * ((Kmax : ℝ) *
          ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) *
          (2 : ℝ) ^ 128) =
        4 * (2 : ℝ) ^ 128 * 2 * (Kmax : ℝ) *
          ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hεβ : (2 * cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      Fintype.card Fp3Model / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
    rw [hcardK]
    have hLJ_nn : 0 ≤ (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) := by
      have hnum_nn : 0 ≤ (p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup := by
        have h1 : ((p : ℝ) / q) ^ 2 ≤ (p : ℝ) / q := by nlinarith
        linarith
      have hden_pos : 0 < ((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup := sub_pos.mpr hgap
      have h1m : 0 ≤ 1 - (p : ℝ) / q := sub_nonneg.mpr hθ1
      positivity
    have hnum : 2 * cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        ((2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : (2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) / (B : ℝ) =
          2 * ((Cd : ℝ) / (B : ℝ)) + (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      calc 2 * cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
              (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
              ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)
          ≤ 2 * (((Cd : ℝ) / (B : ℝ)) * (2 : ℝ) ^ H) + (LJ_ub : ℝ) * (2 : ℝ) ^ H :=
            add_le_add le_rfl hLJ'
        _ = (2 * ((Cd : ℝ) / (B : ℝ)) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by ring
        _ = ((2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) / (B : ℝ)) * (2 : ℝ) ^ H := by rw [← hdiv]
        _ ≤ ((2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
            mul_le_mul_of_nonneg_left h2H
              (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hBpos.le)
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    refine (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_)
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hβ_r : (4 : ℝ) * (2 : ℝ) ^ 128 * (2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hβ_exact
    have hmul : (4 * (B : ℝ)) *
        ((2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) / (B : ℝ) * (2 : ℝ) ^ Hmax * (2 : ℝ) ^ 128) =
        4 * (2 : ℝ) ^ 128 * (2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hβ_r) (by positivity)
  exact rbrSound_pcsTensorJoint_johnson_log_of_curveListCA goldilocksExt3_fieldModel params shape
    wf curveListCA_fp3 hheight hθ0 hθ1 hgap hcT0 hT hKM hεα hεβ hq

/-- **100% Unconditional 128-Bit Joint-Agreement Johnson `RbrSound` (`v6`, `θ = 71 / 128`,
`logMaxHeight ≤ 31`, up to `2 ^ 29 ≈ 536M` rows)**. -/
theorem rbrSound_pcsTensorJoint_johnson_v6_full (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 128 ≤ params.numQueries) (hqpow : params.queryPowBits = 20)
    (hmax : logMaxHeight params.logBlowup shape ≤ 31)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans (by decide))
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensorJoint P.ldt P.shift (tensorCoord params shape) (71 / 128) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorJoint_johnson_log_of_profile 2 71 128 9 28 3 31 32 params shape hbl
      (by decide) hmax (by decide) hheight hk
      (by rw [hqpow]; exact johnson_71_128_ge_128_pow20_le_three_quarters_128 hqn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional 128-Bit Joint-Agreement Johnson `RbrSound` (`v6`, `θ = 569 / 1024`,
`logMaxHeight ≤ 31`, up to `2 ^ 29 ≈ 536M` rows)**. -/
theorem rbrSound_pcsTensorJoint_johnson_v6_569_1024_full (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 128 ≤ params.numQueries) (hqpow : params.queryPowBits = 20)
    (hmax : logMaxHeight params.logBlowup shape ≤ 31)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans (by decide))
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensorJoint P.ldt P.shift (tensorCoord params shape) (569 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorJoint_johnson_log_of_profile 2 569 1024 9 27 3 31 32 params shape hbl
      (by decide) hmax (by decide) hheight hk
      (by rw [hqpow]; exact johnson_569_1024_ge_128_pow20_le_three_quarters_128 hqn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

theorem rbrSound_pcsTensorMultiJoint_johnson_log_of_profile
    (lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ) (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hKpos : 1 ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : (2 * q ^ 2 * p * 2 ^ lb + q ^ 3 + 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ 128 * 2 * Kmax *
      (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift (tensorCoordMulti params shape arities)
          ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  intro wf hsum P
  set H := logMaxHeight params.logBlowup shape
  set B : ℕ := 2 ^ lb
  have hB2 : 2 ≤ B := calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ lb := Nat.pow_le_pow_right two_pos hlb
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
    simp at hgap_nat
  have hθ0 : (0 : ℝ) < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hq_pos)
  have hθ1 : (p : ℝ) / q ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hq_pos)]; exact_mod_cast hpq
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((p : ℝ) / q) ^ 2 := by
    rw [hbl, div_pow, one_pow, div_pow]
    have hgap_r : ((q : ℝ) ^ 2) < (2 : ℝ) ^ lb * (p : ℝ) ^ 2 := by exact_mod_cast hgap_nat
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((p : ℝ) ^ 2)]
    exact hgap_r
  set Cd := curveListRatioBound B Rmax Lmax
  set cT : ℝ := ((Cd : ℝ) / (B : ℝ)) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hcoeff_level : ∀ (c k : ℕ), c ≤ arities.sum → 2 ≤ k →
      CurveListCAProof.curveListThreshold (2 ^ (H - c))
        (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - c)⌉₊ k ≤
        (k - 1) * (Cd * (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)) := by
    intro c k hc hk2
    set nj : ℕ := 2 ^ (H - c)
    set dj : ℕ := 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen
    set Aj : ℕ := ⌈((p : ℝ) / q) * (nj : ℝ)⌉₊
    have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
      unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
    have hnj_eq : nj = B * dj := by
      dsimp only [nj, dj, B]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hdj_pos : 1 ≤ dj := Nat.mul_pos (pow_pos two_pos _) (pow_pos two_pos _)
    have hnj_pos : 0 < nj := pow_pos two_pos _
    have hprod_pos : (0 : ℝ) < ((p : ℝ) / q) * (nj : ℝ) :=
      mul_pos hθ0 (Nat.cast_pos.mpr hnj_pos)
    have hAj_pos : 1 ≤ Aj := Nat.ceil_pos.mpr hprod_pos
    have hAj_le : Aj ≤ nj := by
      apply Nat.ceil_le.mpr
      calc ((p : ℝ) / q) * (nj : ℝ) ≤ 1 * (nj : ℝ) :=
            mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
        _ = (nj : ℝ) := one_mul _
    have hAj_lo : p * nj ≤ q * Aj := by
      have h1 : ((p : ℝ) / q) * (nj : ℝ) ≤ (Aj : ℝ) := Nat.le_ceil _
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (p : ℝ) * (nj : ℝ) ≤ (q : ℝ) * (Aj : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hq_r.le
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hAj_hi : q * (Aj - 1) < p * nj := by
      have h1 : (Aj : ℝ) < ((p : ℝ) / q) * (nj : ℝ) + 1 := Nat.ceil_lt_add_one hprod_pos.le
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (q : ℝ) * ((Aj - 1 : ℕ) : ℝ) < (p : ℝ) * (nj : ℝ) := by
        rw [Nat.cast_sub hAj_pos, Nat.cast_one]
        have hsub : (Aj : ℝ) - 1 < ((p : ℝ) / q) * (nj : ℝ) := by linarith
        have := mul_lt_mul_of_pos_left hsub hq_r
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff nj dj Aj k hk2
    have hnat2 := curveListCoeff_le_of_ratio hdj_pos hB2 hnj_eq hq_pos hgap_nat
      hAj_lo hAj_hi hAj_le hAj_pos hR hL
    have hnj_cast : ((nj : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by dsimp only [nj]; push_cast; rfl
    rw [← hnj_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ j * cT := by
    intro j hj
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_eq : B * (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen) =
        2 ^ (H - cumLogArity arities j) := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H := by
      have h1 : ((B * (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen) : ℕ) : ℝ) =
          ((2 ^ (H - cumLogArity arities j) : ℕ) : ℝ) := by rw [hdj_eq]
      rw [Nat.cast_mul] at h1
      rw [h1]
      exact two_pow_sub_le_half_pow_mul (le_cumLogArity_of_pos arities hpos hj) (hc.trans hsum)
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    have hrew : (1 / 2 : ℝ) ^ j * ((Cd : ℝ) / (B : ℝ) * (2 : ℝ) ^ H) =
        (Cd : ℝ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H) / (B : ℝ) := by ring
    rw [hrew, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ H) :=
          mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hT_fold : ∀ i < arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℝ) ≤ cT := by
    intro i hi
    have hc1 : cumLogArity arities (i + 1) ≤ arities.sum := cumLogArity_le_sum arities (i + 1)
    have h2le : 2 ≤ 2 ^ arities.getD i 1 + 1 := by
      have : 1 ≤ 2 ^ arities.getD i 1 := Nat.one_le_pow _ 2 two_pos; omega
    have hnat := hcoeff_level (cumLogArity arities (i + 1)) (2 ^ arities.getD i 1 + 1) hc1 h2le
    have hcum_s : cumLogArity arities (i + 1) = cumLogArity arities i + arities.getD i 1 := by
      have hs := P.cum_succ hi
      simpa only [P, modelParamsMulti, Compiled.MultiParams.cum, Compiled.MultiParams.logArity,
        List.getD_eq_getElem _ _ hi] using hs
    have hmd : 2 ^ arities.getD i 1 *
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen) =
        2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hdj_le : B * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) ≤
        2 ^ H := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hnat' : CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) ≤
        Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
      rw [Nat.add_sub_cancel] at hnat
      calc _ ≤ 2 ^ arities.getD i 1 *
              (Cd * (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)) :=
            hnat
        _ = Cd * (2 ^ arities.getD i 1 *
              (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)) := by
            ring
        _ = Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
            rw [hmd]
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      exact_mod_cast hnat'
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hcardK : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hLJ' : (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ Hmax := by exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
    (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
    Fintype.card Fp3Model := by
    rw [hcardK]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ Hmax := by exact_mod_cast Nat.one_le_pow Hmax 2 two_pos
    have hpowK : (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (2 : ℝ) ^ Kmax := by exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hbase_nn : 0 ≤ ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) hBpos.le
    have hsum1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ) + 1 := by field_simp [hBpos.ne']; ring
      have hsumH : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H + 1 := by dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax :=
        mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) (Nat.cast_nonneg _))
      rw [hdiv]; linarith
    have hprod1 : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
        (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
      calc _ ≤ ((((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
            (2 : ℝ) ^ Kmax :=
            mul_le_mul hsum1 hpowK (by positivity) (mul_nonneg hbase_nn (by positivity))
        _ = (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
            rw [mul_assoc, pow_add]
    refine hprod1.trans ?_
    have hKM_r : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) * (2 : ℝ) ^ (Hmax + Kmax) ≤
        (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hKM_exact
    rw [div_mul_eq_mul_div, div_le_iff₀ hBpos, mul_comm ((Goldilocks.order : ℝ) ^ 3)]
    exact hKM_r
  have hα_frac : 2 * ((Kmax : ℝ) *
      ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) /
      ((Goldilocks.order : ℝ) ^ 3) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 128 * 2 * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        (2 * ((Kmax : ℝ) *
          ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) *
          (2 : ℝ) ^ 128) =
        4 * (2 : ℝ) ^ 128 * 2 * (Kmax : ℝ) *
          ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hcoeff_nn : 0 ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
    mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
      hBpos.le) (by positivity)
  have hεα : 2 *
      (((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
        Fintype.card Fp3Model) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
    rw [hcardK]
    have hcomb2 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h2LJ : 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ 2 * (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      have h1 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by dsimp only [cT]; linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H
        (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    have hk_r : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) ≤
        (Kmax : ℝ) := by exact_mod_cast hk
    have hinner : ((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) ≤
        (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
      calc _ ≤ ((tensorNumChallenges (maxWidth shape) +
              tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
            ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_right hk_r hcoeff_nn
    have hnum : 2 *
        (((tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
          (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
              (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
            ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H))) ≤
        2 * ((Kmax : ℝ) *
          ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) :=
      mul_le_mul_of_nonneg_left hinner (by norm_num)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac
  have hεβ : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      Fintype.card Fp3Model / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
    rw [hcardK]
    have hLJ_nn : 0 ≤ (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) := by
      have hnum_nn : 0 ≤ (p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup := by
        have h1 : ((p : ℝ) / q) ^ 2 ≤ (p : ℝ) / q := by nlinarith
        linarith
      have hden_pos : 0 < ((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup := sub_pos.mpr hgap
      have h1m : 0 ≤ 1 - (p : ℝ) / q := sub_nonneg.mpr hθ1
      positivity
    have hK1 : (1 : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hKpos
    have hnum : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        2 * ((Kmax : ℝ) *
          ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by
        have hLJ_nn2 : (0 : ℝ) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
        dsimp only [cT]; linarith
      have h2 : ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      have h3 : (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax ≤
          (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
        calc _ = 1 * _ := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hK1 hcoeff_nn
      calc _ ≤ _ := h1.trans (h2.trans h3)
        _ = 1 * _ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hcoeff_nn)
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    exact (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac)
  exact rbrSound_pcsTensorMultiJoint_johnson_log_of_curveListCA goldilocksExt3_fieldModel params
    shape arities wf hpos hsum curveListCA_fp3 hsum_eq hθ0 hθ1 hgap hcT0 hT_batch hT_fold hKM
    hεα hεβ hq

/-- **100% Unconditional 128-Bit Joint-Agreement Multi-Arity Johnson `RbrSound` for
`FriParams.compact400KBBalanced`** (`θ = 77 / 256`, `kCol + kOpen ≤ 32`, full Goldilocks
two-adicity `logMaxHeight ≤ 32`). -/
theorem rbrSound_pcsTensorMultiJoint_compact400KBBalanced_full (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBBalanced.logBlowup shape ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBBalanced.logFinalHeight =
      logMaxHeight FriParams.compact400KBBalanced.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBBalanced.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBBalanced shape hmax
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBBalanced.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBBalanced shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBBalanced arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBBalanced shape arities)
          (77 / 256) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile 4 77 256 5 33 6 32 32
      FriParams.compact400KBBalanced shape arities rfl (by decide) hmax le_rfl hpos hsum_eq
      hk (by decide) (johnson_77_256_compact400KB_le le_rfl le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional 128-Bit Joint-Agreement Multi-Arity Johnson `RbrSound` for
`FriParams.ultraCompact400KBZk`** (`θ = 37 / 128`, `kCol + kOpen ≤ 32`, `logMaxHeight ≤ 31`,
up to `2 ^ 27 ≈ 134M` rows). -/
theorem rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_full (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape ≤ 31)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.ultraCompact400KBZk.logFinalHeight =
      logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.ultraCompact400KBZk.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.ultraCompact400KBZk shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.ultraCompact400KBZk shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.ultraCompact400KBZk arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.ultraCompact400KBZk shape arities)
          (37 / 128) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile 4 37 128 6 39 8 31 32
      FriParams.ultraCompact400KBZk shape arities rfl (by decide) hmax (by decide) hpos hsum_eq
      hk (by decide) (johnson_37_128_ultraCompact400KB_le le_rfl le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional 128-Bit Joint-Agreement Multi-Arity Johnson `RbrSound` for
`FriParams.ultraCompact400KBZkLb5`** (`lb = 5`, `θ = 27 / 128`, `kCol + kOpen ≤ 32`,
`logMaxHeight ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJoint_ultraCompact400KBZkLb5_full (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.ultraCompact400KBZkLb5.logBlowup shape ≤ 31)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.ultraCompact400KBZkLb5.logFinalHeight =
      logMaxHeight FriParams.ultraCompact400KBZkLb5.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.ultraCompact400KBZkLb5.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.ultraCompact400KBZkLb5 shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.ultraCompact400KBZkLb5.logBlowup shape := by
      omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.ultraCompact400KBZkLb5 shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.ultraCompact400KBZkLb5 arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.ultraCompact400KBZkLb5 shape arities)
          (27 / 128) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile 5 27 128 5 47 11 31 32
      FriParams.ultraCompact400KBZkLb5 shape arities rfl (by decide) hmax (by decide) hpos hsum_eq
      hk (by decide) (johnson_27_128_ultraCompact400KBLb5_le le_rfl le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional 128-Bit Joint-Agreement Multi-Arity Johnson `RbrSound` for
`FriParams.compact400KBBalancedLb5`** (`lb = 5`, `θ = 109 / 512`, `kCol + kOpen ≤ 32`,
`logMaxHeight ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJoint_compact400KBBalancedLb5_full (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBBalancedLb5.logBlowup shape ≤ 31)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBBalancedLb5.logFinalHeight =
      logMaxHeight FriParams.compact400KBBalancedLb5.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBBalancedLb5.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBBalancedLb5 shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBBalancedLb5.logBlowup shape := by
      omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBBalancedLb5 shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBBalancedLb5 arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBBalancedLb5 shape arities)
          (109 / 512) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile 5 109 512 5 46 11 31 32
      FriParams.compact400KBBalancedLb5 shape arities rfl (by decide) hmax (by decide) hpos hsum_eq
      hk (by decide) (johnson_109_512_compact400KBBalancedLb5_le le_rfl le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional 128-Bit Joint-Agreement Multi-Arity Johnson `RbrSound` for
`FriParams.compact400KBFastLb5`** (`lb = 5`, `θ = 109 / 512`, `kCol + kOpen ≤ 32`,
`logMaxHeight ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJoint_compact400KBFastLb5_full (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBFastLb5.logBlowup shape ≤ 31)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBFastLb5.logFinalHeight =
      logMaxHeight FriParams.compact400KBFastLb5.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBFastLb5.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBFastLb5 shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBFastLb5.logBlowup shape := by
      omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBFastLb5 shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBFastLb5 arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBFastLb5 shape arities)
          (109 / 512) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile 5 109 512 5 46 11 31 32
      FriParams.compact400KBFastLb5 shape arities rfl (by decide) hmax (by decide) hpos hsum_eq
      hk (by decide) (johnson_109_512_compact400KBFastLb5_le le_rfl le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

end JointPcsGoldilocks

/-! ## 3. Numeric `roundErrJ1 ≤ (3 / 4) / 2 ^ 128` and Supported-Shard Joint PCS Corollaries -/

section JohnsonLogupHelpers

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- **Numeric round bound for single-shard Johnson STARK + LogUp balance over `GoldilocksExt3`.**
Every round error (including Round 0 `β` and Round 1 `γ` LogUp Schwartz–Zippel union-bounded over
the single-shard Johnson list of size `≤ L`) is at most `(3 / 4) / 2 ^ 128`, provided the system
bounds multiplied by `L` fit under `(3 / 4) · p ^ 3 / 2 ^ 128 ≈ 2 ^ 63.6`. -/
theorem roundErrJ1_le_128 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hB : 4 * 2 ^ 128 * (L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ1 starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  unfold roundErrJ1
  split_ifs with h0 h1 h2 h3
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (2 * itemBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hG
    push_cast at h ⊢; linarith
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h ⊢; linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
/-- Joint tensor PCS bound for every Johnson-supported `v6` shard (`θ = 569 / 1024`,
`maxLogDegree + 2 ≤ 31`). -/
theorem rbrSound_pcsTensorJointJ_v6_569 (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (htwo : sys.maxLogDegree + 2 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape starkModel sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord starkModel sys hs.sup) (569 / 1024) hs.sup.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorJointJ_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 31 :=
    hs.sup.height.trans (by rw [hbl]; exact htwo)
  have hheight : sys.fri.logFinalHeight ≤ logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) :=
    (hs.sup.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensorJoint_johnson_v6_569_1024_full sys.fri (v.shape starkModel sys) hbl hqn
    hqpow hmax hheight hs.cap

omit [Inhabited D] [DecidableEq D] in
/-- Joint tensor PCS bound for every Johnson-supported `v6` shard (`θ = 71 / 128`,
`maxLogDegree + 2 ≤ 31`). -/
theorem rbrSound_pcsTensorJointJ_v6_71 (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (htwo : sys.maxLogDegree + 2 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape starkModel sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord starkModel sys hs.sup) (71 / 128) hs.sup.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorJointJ_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 31 :=
    hs.sup.height.trans (by rw [hbl]; exact htwo)
  have hheight : sys.fri.logFinalHeight ≤ logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) :=
    (hs.sup.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensorJoint_johnson_v6_full sys.fri (v.shape starkModel sys) hbl hqn hqpow
    hmax hheight hs.cap

omit [Inhabited D] [DecidableEq D] in
/-- Joint multi-arity tensor PCS bound for every Johnson-supported `FriParams.compact400KBBalanced`
shard (`θ = 77 / 256`, full Goldilocks two-adicity `maxLogDegree + 4 ≤ 32`). -/
theorem rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (77 / 256) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 32 := hs.sup.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBBalanced_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- Joint multi-arity tensor PCS bound for every Johnson-supported `FriParams.ultraCompact400KBZk`
shard (`θ = 37 / 128`, `maxLogDegree + 4 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (37 / 128) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 31 :=
    hs.sup.height.trans (by rw [hlb]; exact htwo)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- Joint multi-arity tensor PCS bound for every Johnson-supported
`FriParams.ultraCompact400KBZkLb5` shard (`θ = 27 / 128`, `maxLogDegree + 5 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZkLb5 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZkLb5) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (27 / 128) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 31 :=
    hs.sup.height.trans (by rw [hlb]; exact htwo)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_ultraCompact400KBZkLb5_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- Joint multi-arity tensor PCS bound for every Johnson-supported
`FriParams.compact400KBBalancedLb5` shard (`θ = 109 / 512`, `maxLogDegree + 5 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJ_compact400KBBalancedLb5 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalancedLb5) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (109 / 512) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 31 :=
    hs.sup.height.trans (by rw [hlb]; exact htwo)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBBalancedLb5_full _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
/-- Joint multi-arity tensor PCS bound for every Johnson-supported
`FriParams.compact400KBFastLb5` shard (`θ = 109 / 512`, `maxLogDegree + 5 ≤ 31`). -/
theorem rbrSound_pcsTensorMultiJointJ_compact400KBFastLb5 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFastLb5) (hcap : 0 < sys.fri.maxLogArity)
    (htwo : sys.maxLogDegree + 5 ≤ 31)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (109 / 512) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 31 :=
    hs.sup.height.trans (by rw [hlb]; exact htwo)
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBFastLb5_full _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

end JohnsonLogupHelpers

/-! ## 4. Concrete Single-Shard (`S = 1`) Johnson STARK + LogUp Balance Theorems over `Fp^3` -/

section ConcreteJohnsonLogup

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

private theorem digest64_collapse_128 {M : ℕ} {p : ℝ}
    (hp : p ≤ (M : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (M : ℝ) ^ 2 / (2 * Fintype.card Digest64))
    (hM : M ≤ 2 ^ 128) :
    p ≤ (M : ℝ) / 2 ^ 128 := by
  refine hp.trans ?_
  have hcol := digest64_sponge_collision_le_quarter_128 hM
  calc (M : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (M : ℝ) ^ 2 / (2 * Fintype.card Digest64)
      ≤ (M : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) + (M : ℝ) / (4 * 2 ^ 128) := add_le_add le_rfl hcol
    _ = (M : ℝ) / 2 ^ 128 := by ring

/-- **Single-shard (`B.shards = 1`) Johnson-regime `v6` STARK soundness + LogUp balance
(`θ = 569 / 1024`, `L = 5`, `c = 3 / 2` sponge ROM)** over `GoldilocksExt3`, for arbitrary
numbers of circuits and heights (up to `2 ^ 29 ≈ 536M` rows), with per-query error
`(3 / 4) / 2 ^ 128`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1_v6_569 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJointJ_v6_569 sys hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B 5 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-shard (`B.shards = 1`) Johnson-regime `v6` STARK soundness + LogUp balance,
`BLAKE2b-512` (`Digest64`) literal bound `≤ N / 2 ^ 128` for `N ≤ 2 ^ 128`.** -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1_v6_569_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 :=
  digest64_collapse_128
    (soundness_verifyBatchTensorPrunedSpongeJ1_v6_569 B s₀ sys hbl hqn hqpow hplain hfixed
      hheightOk htwo hshards1 hN hNp hB hG hC hZ hfslots hslots hcommit hquery hwidth hadv attempt)
    hQ

/-- **Single-shard (`B.shards = 1`) Johnson-regime `v6` STARK soundness + LogUp balance
(`θ = 71 / 128`, `L = 5`, `c = 3 / 2` sponge ROM)** over `GoldilocksExt3`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1_v6_71 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (71 / 128) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSpongeJ1 s₀ starkModel sys (71 / 128) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJointJ_v6_71 sys hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B 5 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-shard (`B.shards = 1`) Johnson-regime `v6` (`θ = 71 / 128`) STARK soundness + LogUp
balance, `Digest64` literal bound `≤ N / 2 ^ 128`.** -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1_v6_71_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (71 / 128) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 :=
  digest64_collapse_128
    (soundness_verifyBatchTensorPrunedSpongeJ1_v6_71 B s₀ sys hbl hqn hqpow hplain hfixed
      hheightOk htwo hshards1 hN hNp hB hG hC hZ hfslots hslots hcommit hquery hwidth hadv attempt)
    hQ

/-- **Single-proof (`Stark.verifyTensor`) Johnson-regime `v6` STARK soundness + LogUp balance
(`θ = 569 / 1024`, `L = 5`, `c = 3 / 2` sponge ROM)** over `GoldilocksExt3`. -/
theorem soundness_verifyTensorPrunedSpongeJ1_v6_569 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f
              (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJointJ_v6_569 sys hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B 5 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-proof (`Stark.verifyTensor`) Johnson-regime `v6` STARK soundness + LogUp balance,
`Digest64` literal bound `≤ N / 2 ^ 128`.** -/
theorem soundness_verifyTensorPrunedSpongeJ1_v6_569_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64) (hbl : sys.fri.logBlowup = 2)
    (hqn : 128 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f
              (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 :=
  digest64_collapse_128
    (soundness_verifyTensorPrunedSpongeJ1_v6_569 B s₀ sys hbl hqn hqpow hplain hfixed
      hheightOk htwo hshards hN hNp hB hG hC hZ hfslots hslots hcommit hquery hwidth hadv attempt)
    hQ

/-- **Single-shard (`B.shards = 1`) Johnson-regime `EP1` STARK soundness + LogUp balance for
`FriParams.compact400KBBalanced` (`lb = 4`, `q = 58`, `pow = 28`, `θ = 77 / 256`, `L = 8`,
`c = 3 / 2` sponge ROM)** over `GoldilocksExt3`, for arbitrary #circuits and #heights! -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1 s₀ starkModel sys hcap (77 / 256) B
    hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ1_le_128 sys B 8 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-shard (`B.shards = 1`) Johnson-regime `EP1` (`compact400KBBalanced`) STARK soundness
+ LogUp balance, `BLAKE2b-512` (`Digest64`) literal bound `≤ N / 2 ^ 128` for `N ≤ 2 ^ 128`.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  exact digest64_collapse_128
    (soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_compact400KBBalanced B s₀ sys hfri hplain
      hfixed hheightOk htwo hshards1 hN hNp hB hG hC hZ hfslots hslots hwidth hadv attempt)
    hQ

/-- **Single-shard (`B.shards = 1`) Johnson-regime `EP1` STARK soundness + LogUp balance for
`FriParams.ultraCompact400KBZk` (`lb = 4`, `q = 55`, `pow = 30`, `θ = 37 / 128`, `L = 10`,
`maxLogDegree + 4 ≤ 31`, `c = 3 / 2` sponge ROM)** over `GoldilocksExt3`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1 s₀ starkModel sys hcap (37 / 128) B
    hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
    hshards1 hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B 10 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-shard (`B.shards = 1`) Johnson-regime `EP1` (`ultraCompact400KBZk`) STARK soundness
+ LogUp balance, `BLAKE2b-512` (`Digest64`) literal bound `≤ N / 2 ^ 128` for `N ≤ 2 ^ 128`.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  exact digest64_collapse_128
    (soundness_verifyBatchTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk B s₀ sys hfri hplain
      hfixed hheightOk htwo hshards1 hN hNp hB hG hC hZ hfslots hslots hwidth hadv attempt)
    hQ

/-- **Single-proof (`Stark.verifyTensorMultiArity`) Johnson-regime `EP1` (`compact400KBBalanced`)
STARK soundness + LogUp balance (`θ = 77 / 256`, `L = 8`, `c = 3 / 2` sponge ROM).** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1 s₀ starkModel sys hcap (77 / 256) B
    hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJ1_le_128 sys B 8 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-proof (`Stark.verifyTensorMultiArity`) Johnson-regime `EP1` (`compact400KBBalanced`)
STARK soundness + LogUp balance, `Digest64` literal bound `≤ N / 2 ^ 128`.** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  exact digest64_collapse_128
    (soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced B s₀ sys hfri hplain
      hfixed hheightOk htwo hshards hN hNp hB hG hC hZ hfslots hslots hwidth hadv attempt)
    hQ

/-- **Single-proof (`Stark.verifyTensorMultiArity`) Johnson-regime `EP1` (`ultraCompact400KBZk`)
STARK soundness + LogUp balance (`θ = 37 / 128`, `L = 10`, `c = 3 / 2` sponge ROM).** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1 s₀ starkModel sys hcap (37 / 128) B
    hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
    hshards hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfri hcap htwo v hs)
    (roundErrJ1_le_128 sys B 10 hB hG hC hZ) (by positivity) hadv attempt

/-- **Single-proof (`Stark.verifyTensorMultiArity`) Johnson-regime `EP1` (`ultraCompact400KBZk`)
STARK soundness + LogUp balance, `Digest64` literal bound `≤ N / 2 ^ 128`.** -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  exact digest64_collapse_128
    (soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk B s₀ sys hfri hplain
      hfixed hheightOk htwo hshards hN hNp hB hG hC hZ hfslots hslots hwidth hadv attempt)
    hQ

end ConcreteJohnsonLogup

end Cryptix.CertiFRI.P3.GoldilocksExt3
