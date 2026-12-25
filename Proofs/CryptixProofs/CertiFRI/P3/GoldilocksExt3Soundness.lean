import CryptixProofs.CertiFRI.P3.GoldilocksExt3Model
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.Exec.Stark.PrunedTensor
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge
import CryptixProofs.CertiFRI.Exec.SoundnessTensorSponge

/-!
# Tensor-Batched STARK Soundness over Goldilocks Cubic Extension `Fp3` (`Protocol v6`)

Instantiates the complete tensor-batched STARK soundness stack
(`Exec/Stark/{StateTensor,GoodLogTensor,SoundnessTensor,PrunedTensor}.lean`) at
`GoldilocksExt3.starkModel` (`Fp3Model ≃+* GF(p)[Y] / (Y^3 - Y - 1)`,
`|Fp3Model| = Goldilocks.order ^ 3 ≈ 2 ^ 192`) with ZERO field-model or
unproven proximity assumptions.

## Contents

1. **Adaptive-ROM `RbrSound` interface (directly instantiable by `DynamicRom`):**
   * `GoldilocksExt3.rbrSound_starkTensor_ud`: unconditional unique-decoding
     `RbrSound r (sdoomedTensor starkModel sys V (1 - δ) B)` over shape-independent
     `UTensorChal Fp3Model fslots slots width` with tight tensor PCS error
     `pcsErrTensor sys 3 δ` (linear in `kColMax + kOpenMax` and `2 ^ (maxLogDegree + logBlowup)`).
   * `GoldilocksExt3.sdoomedTensor_nil`, `GoldilocksExt3.settles_interpTensor`:
     base-case doom and Merkle-hit `Settles` lemmas matching `DynamicRom.soundness_dynamic_rom`.
   * `GoldilocksExt3.rbrSound_pcsTensor_johnson`: **100% unconditional**
     Johnson-regime `RbrSound` for tensor-batched FRI over `Fp3Model`, discharging
     `CurveListCA` internally via `Cryptix.CertiFRI.P3.Exec.curveListCA_fp3`.
     *(Note: the unconditional `CurveListCA` (`m = 2`) union-bound reduction carries the
     factor `2 ^ (kCol + kOpen) - 1`; achieving `M`-independent logarithmic `(kCol + kOpen)`
     scaling in the Johnson regime requires discharging `BatchedLineListCA Fp3Model` via an
     interleaved-word Johnson peeling proof — see `Exec/SoundnessTensor.lean`.)*

2. **Unpruned Tensor STARK Soundness over `GoldilocksExt3`:**
   * `GoldilocksExt3.soundness_verifyTensor`
   * `GoldilocksExt3.soundness_verifyBatchTensor`
   * `GoldilocksExt3.soundness_verifyTensor_lookups`
   * `GoldilocksExt3.soundness_verifyBatchTensor_lookups`

3. **Pruned-MMCS (`Cryptix.CertiFRI.P3.prunedMmcs`) Tensor STARK Soundness over `GoldilocksExt3`:**
   * `GoldilocksExt3.soundness_verifyTensorPruned`
   * `GoldilocksExt3.soundness_verifyBatchTensorPruned`
   * `GoldilocksExt3.soundness_verifyTensorPruned_lookups`
   * `GoldilocksExt3.soundness_verifyBatchTensorPruned_lookups`

4. **Concrete Digest Instantiations (`Digest` = `2 ^ 256`, `Digest64` = `2 ^ 512`):**
   * `GoldilocksExt3.soundness_verifyBatchTensorPruned_digest32`
   * `GoldilocksExt3.soundness_verifyBatchTensorPruned_digest64`
   * `GoldilocksExt3.soundness_verifyBatchTensorPruned_lookups_digest32`
   * `GoldilocksExt3.soundness_verifyBatchTensorPruned_lookups_digest64`
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp

/-! ## 1. Adaptive-ROM `RbrSound` Interface (`DynamicRom` Bridge) -/

section DynamicRomInterface

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

/-- **Unconditional unique-decoding `RbrSound` for the `Fp3` tensor-batched STARK**
over shape-independent challenges `UTensorChal Fp3Model fslots slots width`.
Directly plugs into adaptive-ROM theorems (`DynamicRom.soundness_dynamic_rom`). -/
theorem rbrSound_starkTensor_ud (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup ≤ 1) (htwo : sys.maxLogDegree ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r (sdoomedTensor (fslots := fslots) (slots := slots) (width := width)
        starkModel sys V (1 - δ) B)
      (roundErr starkModel sys B (pcsErrTensor (K := Fp3Model) sys 3 δ)) :=
  rbrSound_sdoomedTensor_ud starkModel sys V B hδ hrate htwo hfslots hslots hcommit hquery hwidth r

/-- The empty `Fp3` tensor-batched STARK transcript is doomed. -/
theorem sdoomedTensor_nil_fp3 (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt3 D) (θ : ℝ) (B : Bounds) :
    sdoomedTensor (fslots := fslots) (slots := slots) (width := width)
      starkModel sys V θ B 0 .nil :=
  sdoomedTensor_nil starkModel sys V θ B

omit [Inhabited D] in
/-- `interpTensor` settles on committed Merkle rows up to a digest hit (`Settles`). -/
theorem settles_interpTensor_fp3 (B : Bounds) (r : ℕ) :
    Settles
      (fun (l : Log (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)) j m =>
        interpTensor B r l j m)
      (Hit (fun _ => digestsOf B) r) :=
  settles_interpTensor B r

/-- **100% Unconditional Johnson-regime `RbrSound` for tensor-batched FRI over `Fp3Model`**,
discharging `CurveListCA` internally via `Cryptix.CertiFRI.P3.Exec.curveListCA_fp3` (zero unproven
proximity hypotheses). Uses the `m = 2` union-bound reduction `tensor2DMCA_of_curveMCA_two`;
the batching round error carries the factor `2 ^ (kCol + kOpen)`. -/
theorem rbrSound_pcsTensor_johnson (params : FriParams) (shape : ClaimShape)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ params.logBlowup < θ ^ 2)
    {cT : ℝ} (hcT0 : 0 ≤ cT)
    (hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (CurveListCAProof.curveListThreshold
        (2 ^ (logMaxHeight params.logBlowup shape - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈θ * (2 : ℝ) ^ (logMaxHeight params.logBlowup shape - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * cT)
    {εmax : ℝ}
    (hα : ((2 ^ (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) : ℕ) : ℝ) *
        (cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        (Goldilocks.order : ℝ) ^ 3 ≤ εmax)
    (hβ : (2 * cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ εmax)
    (hq : θ ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) :
    let wf := goldilocksExt3_wellFormed params shape hmax
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) θ P.queries))
      (fun _ => εmax) := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  rw [← hcard] at hα hβ
  exact rbrSound_pcsTensor_johnson_of_curveListCA goldilocksExt3_fieldModel params shape
    (goldilocksExt3_wellFormed params shape hmax) Cryptix.CertiFRI.P3.Exec.curveListCA_fp3
    hheight hθ0 hθ1 hgap hcT0 hT hα hβ hq

/-- **Tier-2 100% Unconditional Logarithmic-Scaling Johnson `RbrSound` for tensor-batched FRI
over `Fp3Model`**, discharging `BatchedLineListCA` internally from `curveListCA_fp3` via
`batchedLineListCA_of_curveListCA` (linear factor `kCol + kOpen`, ZERO unproven proximity
assumptions!). -/
theorem rbrSound_pcsTensor_johnson_log (params : FriParams) (shape : ClaimShape)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ params.logBlowup < θ ^ 2)
    {cT : ℝ} (hcT0 : 0 ≤ cT)
    (hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (CurveListCAProof.curveListThreshold
        (2 ^ (logMaxHeight params.logBlowup shape - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈θ * (2 : ℝ) ^ (logMaxHeight params.logBlowup shape - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * cT)
    (hKM : (cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
          (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape) + 1) *
      (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
      (Goldilocks.order : ℝ) ^ 3)
    {εmax : ℝ}
    (hα : ((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        (Goldilocks.order : ℝ) ^ 3 ≤ εmax)
    (hβ : (2 * cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ εmax)
    (hq : θ ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) :
    let wf := goldilocksExt3_wellFormed params shape hmax
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) θ P.queries))
      (fun _ => εmax) := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  rw [← hcard] at hKM hα hβ
  exact rbrSound_pcsTensor_johnson_log_of_curveListCA goldilocksExt3_fieldModel params shape
    (goldilocksExt3_wellFormed params shape hmax) Cryptix.CertiFRI.P3.Exec.curveListCA_fp3
    hheight hθ0 hθ1 hgap hcT0 hT hKM hα hβ hq

/-- Profile-driven Tier-2 full-Goldilocks `RbrSound` for binary-arity tensor FRI over `Fp3Model`. -/
private theorem rbrSound_pcsTensor_johnson_log_of_profile
    (lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ)
    (params : FriParams) (shape : ClaimShape)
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
    (hKM_exact : (Cryptix.CertiFRI.P3.Exec.curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ 128 * Kmax *
      (Cryptix.CertiFRI.P3.Exec.curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3)
    (hβ_exact : 4 * 2 ^ 128 *
      (2 * Cryptix.CertiFRI.P3.Exec.curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * LJ_ub) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) ((p : ℝ) / q) P.queries))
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
    rw [div_le_one (Nat.cast_pos.mpr hq_pos)]
    exact_mod_cast hpq
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((p : ℝ) / q) ^ 2 := by
    rw [hbl, div_pow, one_pow, div_pow]
    have hgap_r : ((q : ℝ) ^ 2) < (2 : ℝ) ^ lb * (p : ℝ) ^ 2 := by exact_mod_cast hgap_nat
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((p : ℝ) ^ 2)]
    exact hgap_r
  set Cd := Cryptix.CertiFRI.P3.Exec.curveListRatioBound B Rmax Lmax
  set cT : ℝ := ((Cd : ℝ) / (B : ℝ)) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (CurveListCAProof.curveListThreshold (2 ^ (H - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * cT := by
    intro j k hj hk2
    set nj : ℕ := 2 ^ (H - j)
    set dj : ℕ := 2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen
    set Aj : ℕ := ⌈((p : ℝ) / q) * (nj : ℝ)⌉₊
    have hH_eq : H = numRounds params shape + lb + params.logFinalPolyLen := by
      unfold numRounds
      unfold FriParams.logFinalHeight at hheight ⊢
      dsimp only [H] at hheight ⊢
      rw [hbl] at hheight ⊢
      omega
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
    have hnat2 := Cryptix.CertiFRI.P3.Exec.curveListCoeff_le_of_ratio hdj_pos hB2 hnj_eq hq_pos hgap_nat
      hAj_lo hAj_hi hAj_le hAj_pos hR hL
    have hnat3 : CurveListCAProof.curveListThreshold nj dj Aj k ≤ (k - 1) * (Cd * dj) :=
      hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
    have hBdj_le : B * dj ≤ 2 ^ H := by
      rw [← hnj_eq]; exact Nat.pow_le_pow_right two_pos (Nat.sub_le H j)
    have hcast : (CurveListCAProof.curveListThreshold nj dj Aj k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((Cd : ℝ) * (dj : ℝ)) := by exact_mod_cast hnat3
    have hBdj : (B : ℝ) * (dj : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hBdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    have hCdj : (Cd : ℝ) * (dj : ℝ) ≤ cT := by
      dsimp only [cT]
      rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
      calc (Cd : ℝ) * (dj : ℝ) * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * (dj : ℝ)) := by ring
        _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
    have hnj_cast : ((nj : ℕ) : ℝ) = (2 : ℝ) ^ (H - j) := by dsimp only [nj]; push_cast; rfl
    rw [← hnj_cast]
    exact hcast.trans (mul_le_mul_of_nonneg_left hCdj (Nat.cast_nonneg _))
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ' : (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ Hmax := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
    (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
    (Goldilocks.order : ℝ) ^ 3 := by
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
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H + 1 := by
        dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax :=
        mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) (Nat.cast_nonneg _))
      rw [hdiv]
      linarith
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
  have hεα : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
      (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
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
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by
        dsimp only [cT]; linarith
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
    have hnum : ((tensorNumChallenges (maxWidth shape) +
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
    refine (div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 128 * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        ((Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
          (2 : ℝ) ^ 128) =
        4 * (2 : ℝ) ^ 128 * (Kmax : ℝ) * ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) *
          (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hεβ : (2 * cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 128 := by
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
  exact rbrSound_pcsTensor_johnson_log params shape (hmax.trans hmax32) hheight
    hθ0 hθ1 hgap hcT0 hT hKM hεα hεβ hq

/-- **Tier-2 Full-Goldilocks 100% Unconditional 128-Bit Johnson `RbrSound` (`v6`, `θ = 71 / 128`)**:
holds for ALL shapes with `kCol + kOpen ≤ 32` (`W, M ≤ 2 ^ 16`) and `logMaxHeight ≤ 32`,
with round error literally `(3 / 4) / 2 ^ 128` and ZERO unproven proximity assumptions! -/
theorem rbrSound_pcsTensor_johnson_v6_full (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 128 ≤ params.numQueries) (hqpow : params.queryPowBits = 20)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed params shape hmax
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (71 / 128) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensor_johnson_log_of_profile 2 71 128 9 28 3 32 32 params shape hbl (by decide)
      hmax le_rfl hheight hk
      (by rw [hqpow]; exact Cryptix.CertiFRI.P3.Exec.johnson_71_128_ge_128_pow20_le_three_quarters_128 hqn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)

/-- **Tier-2 Full-Goldilocks 100% Unconditional 128-Bit Johnson `RbrSound` (`v6`, `θ = 569 / 1024`)**:
holds for ALL shapes with `kCol + kOpen ≤ 32` and `logMaxHeight ≤ 32`, with round error
literally `(3 / 4) / 2 ^ 128`! -/
theorem rbrSound_pcsTensor_johnson_v6_569_1024_full (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 128 ≤ params.numQueries) (hqpow : params.queryPowBits = 20)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed params shape hmax
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (569 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 128) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensor_johnson_log_of_profile 2 569 1024 9 27 3 32 32 params shape hbl (by decide)
      hmax le_rfl hheight hk
      (by rw [hqpow]; exact Cryptix.CertiFRI.P3.Exec.johnson_569_1024_ge_128_pow20_le_three_quarters_128 hqn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)

end DynamicRomInterface

/-! ## 2. Unpruned Tensor STARK Soundness over `GoldilocksExt3` -/

section TensorUnpruned

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] {fslots slots width : ℕ}
  (sys : System Goldilocks D) (B : Bounds) {δ : ℝ}

/-- **Unconditional soundness of `Stark.verifyTensor` over `GoldilocksExt3` (`Fp3Model`).** -/
theorem soundness_verifyTensor (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttempt Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorAccepts starkModel sys f (attempt out.1) = true ∧
            Covered B (attempt out.1) ∧
            ViolatesTensor starkModel sys (1 - δ) l f (attempt out.1))
      (experimentTensorStark starkModel sys adv attempt) [] ≤
      (Q + shardQueries sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueries sys 32 : ℕ) * ((Q + shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyTensor_ud starkModel sys B hδ hrate hfixed hheightOk hshards hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional soundness of `Stark.verifyBatchTensor` over `GoldilocksExt3` (`Fp3Model`).** -/
theorem soundness_verifyBatchTensor (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttempt Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCovered B (attempt out.1) ∧
            BatchViolatesTensor starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStark starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueries sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueries sys 32 : ℕ) *
          ((Q + B.shards * shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyBatchTensor_ud starkModel sys B hδ hrate hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional lookup balance for `Stark.verifyTensor` over `GoldilocksExt3`.** -/
theorem soundness_verifyTensor_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttempt Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorAccepts starkModel sys f (attempt out.1) = true ∧
            Covered B (attempt out.1) ∧
            ¬ LookupsBalancedTensor starkModel sys (1 - δ) B l (attempt out.1))
      (experimentTensorStark starkModel sys adv attempt) [] ≤
      (Q + shardQueries sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueries sys 32 : ℕ) * ((Q + shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyTensor_lookups_ud starkModel sys B hδ hrate hplain Fp3Model.two_ne_zero hfixed
    hheightOk hshards hN (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth
    hadv attempt

/-- **Unconditional lookup balance for `Stark.verifyBatchTensor` over `GoldilocksExt3`.** -/
theorem soundness_verifyBatchTensor_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttempt Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCovered B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensor starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStark starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueries sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueries sys 32 : ℕ) *
          ((Q + B.shards * shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyBatchTensor_lookups_ud starkModel sys B hδ hrate hplain Fp3Model.two_ne_zero
    hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth
    hadv attempt

end TensorUnpruned

/-! ## 3. Pruned-MMCS (`prunedMmcs`) Tensor STARK Soundness over `GoldilocksExt3` -/

section TensorPruned

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] {fslots slots width : ℕ}
  (sys : System Goldilocks D) (B : Bounds) {δ : ℝ}

/-- **Unconditional pruned-MMCS soundness of `Stark.verifyTensor` over `GoldilocksExt3`.** -/
theorem soundness_verifyTensorPruned (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ViolatesTensorPruned starkModel sys (1 - δ) l f (attempt out.1))
      (experimentTensorStarkPruned starkModel sys adv attempt) [] ≤
      (Q + shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueriesPruned sys 32 : ℕ) * ((Q + shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyTensorPruned_ud starkModel sys B hδ hrate hfixed hheightOk hshards hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional pruned-MMCS soundness of `Stark.verifyBatchTensor` over `GoldilocksExt3`.** -/
theorem soundness_verifyBatchTensorPruned (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPruned starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPruned starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueriesPruned sys 32 : ℕ) *
          ((Q + B.shards * shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPruned_ud starkModel sys B hδ hrate hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional pruned-MMCS lookup balance for `Stark.verifyTensor` over `GoldilocksExt3`.** -/
theorem soundness_verifyTensorPruned_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B (attempt out.1) ∧
            ¬ LookupsBalancedTensorPruned starkModel sys (1 - δ) B l (attempt out.1))
      (experimentTensorStarkPruned starkModel sys adv attempt) [] ≤
      (Q + shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueriesPruned sys 32 : ℕ) * ((Q + shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyTensorPruned_lookups_ud starkModel sys B hδ hrate hplain Fp3Model.two_ne_zero
    hfixed hheightOk hshards hN (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery
    hwidth hadv attempt

/-- **Unconditional pruned-MMCS lookup balance for `Stark.verifyBatchTensor` over `GoldilocksExt3`.** -/
theorem soundness_verifyBatchTensorPruned_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPruned starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPruned starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueriesPruned sys 32 : ℕ) *
          ((Q + B.shards * shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPruned_lookups_ud starkModel sys B hδ hrate hplain Fp3Model.two_ne_zero
    hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth
    hadv attempt

end TensorPruned

/-! ## 4. Concrete `Digest` (`2^256`) and `Digest64` (`2^512`) Instantiations -/

section ConcreteDigests

variable {fslots slots width : ℕ} (B : Bounds) {δ : ℝ}

/-- **Protocol `v6` (`BLAKE3-256`, `Digest`, `2 ^ 256`) pruned batch tensor STARK soundness**
over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPruned_digest32 (sys : System Goldilocks Digest) (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPruned starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPruned starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueriesPruned sys 32 : ℕ) *
          ((Q + B.shards * shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 256) := by
  have h := soundness_verifyBatchTensorPruned sys B hδ hrate hfixed hheightOk hN hNp htwo hfslots
    hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Protocol `v6` (`BLAKE2b-512`, `Digest64`, `2 ^ 512`) pruned batch tensor STARK soundness**
over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPruned_digest64 (sys : System Goldilocks Digest64) (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPruned starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPruned starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueriesPruned sys 32 : ℕ) *
          ((Q + B.shards * shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 512) := by
  have h := soundness_verifyBatchTensorPruned sys B hδ hrate hfixed hheightOk hN hNp htwo hfslots
    hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest64, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Protocol `v6` (`BLAKE3-256`, `Digest`, `2 ^ 256`) pruned batch tensor STARK lookup balance**
over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPruned_lookups_digest32 (sys : System Goldilocks Digest)
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPruned starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPruned starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueriesPruned sys 32 : ℕ) *
          ((Q + B.shards * shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 256) := by
  have h := soundness_verifyBatchTensorPruned_lookups sys B hδ hrate hplain hfixed hheightOk hN
    hNp htwo hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Protocol `v6` (`BLAKE2b-512`, `Digest64`, `2 ^ 512`) pruned batch tensor STARK lookup balance**
over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPruned_lookups_digest64 (sys : System Goldilocks Digest64)
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedAccepts starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPruned starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPruned starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPruned sys 32 : ℕ) * starkErrTensor starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueriesPruned sys 32 : ℕ) *
          ((Q + B.shards * shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 512) := by
  have h := soundness_verifyBatchTensorPruned_lookups sys B hδ hrate hplain hfixed hheightOk hN
    hNp htwo hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest64, Nat.cast_pow, Nat.cast_ofNat] at h

end ConcreteDigests

/-! ## 5. Incremental Sponge Chaining (`c = 3 / 2`) Tensor STARK Soundness over `GoldilocksExt3` -/

section TensorSponge

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (s₀ : D) (sys : System Goldilocks D) (B : Bounds) {δ : ℝ}

/-- **Unconditional incremental-sponge (`c = 3 / 2`) soundness of `Stark.verifyTensor`**
over `GoldilocksExt3` (`Fp3Model`). Collision term `3 * N ^ 2 / (2 * |D|)` is independent of
`B.shards` and `maxRounds`. -/
theorem soundness_verifyTensorSponge (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → SAttempt Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            Covered B (attempt out.1) ∧
            ViolatesTensorSponge s₀ starkModel sys (1 - δ) l f (attempt out.1))
      (experimentTensorStarkSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + shardQueriesSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + shardQueriesSponge sys B 32 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyTensorSponge_ud s₀ starkModel sys B hδ hrate hfixed hheightOk hshards hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional incremental-sponge (`c = 3 / 2`) soundness of `Stark.verifyBatchTensor`**
over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorSponge (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttempt Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCovered B (attempt out.1) ∧
            BatchViolatesTensorSponge s₀ starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesSponge sys B 32 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchTensorSponge_ud s₀ starkModel sys B hδ hrate hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional pruned-MMCS incremental-sponge (`c = 3 / 2`) soundness of `Stark.verifyTensor`**
over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyTensorPrunedSponge (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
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
            ViolatesTensorPrunedSponge s₀ starkModel sys (1 - δ) l f (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyTensorPrunedSponge_ud s₀ starkModel sys B hδ hrate hfixed hheightOk hshards hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional pruned-MMCS incremental-sponge (`c = 3 / 2`) soundness of
`Stark.verifyBatchTensor`** over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPrunedSponge (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSponge_ud s₀ starkModel sys B hδ hrate hfixed hheightOk hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots hcommit hquery hwidth hadv attempt

/-- **Unconditional pruned-MMCS incremental-sponge (`c = 3 / 2`) lookup balance for
`Stark.verifyBatchTensor`** over `GoldilocksExt3`. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSponge_lookups_ud s₀ starkModel sys B hδ hrate hplain
    Fp3Model.two_ne_zero hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) htwo hfslots hslots
    hcommit hquery hwidth hadv attempt

end TensorSponge

section ConcreteSpongeDigests

variable {fslots slots width : ℕ} (B : Bounds) {δ : ℝ}

/-- **Protocol `v6` (`BLAKE3-256`, `Digest`, `c = 3 / 2`) incremental-sponge pruned batch tensor
STARK soundness** over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPrunedSponge_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest) (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * (2 : ℝ) ^ 256) := by
  have h := soundness_verifyBatchTensorPrunedSponge s₀ sys B hδ hrate hfixed hheightOk hN hNp htwo
    hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Protocol `v6` (`BLAKE2b-512`, `Digest64`, `c = 3 / 2`) incremental-sponge pruned batch tensor
STARK soundness** over `GoldilocksExt3` (`Fp3Model`). -/
theorem soundness_verifyBatchTensorPrunedSponge_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64) (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * (2 : ℝ) ^ 512) := by
  have h := soundness_verifyBatchTensorPrunedSponge s₀ sys B hδ hrate hfixed hheightOk hN hNp htwo
    hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest64, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Protocol `v6` (`BLAKE3-256`, `Digest`, `c = 3 / 2`) incremental-sponge pruned batch tensor
STARK lookup balance** over `GoldilocksExt3`. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest) (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * (2 : ℝ) ^ 256) := by
  have h := soundness_verifyBatchTensorPrunedSponge_lookups s₀ sys B hδ hrate hplain hfixed
    hheightOk hN hNp htwo hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Protocol `v6` (`BLAKE2b-512`, `Digest64`, `c = 3 / 2`) incremental-sponge pruned batch tensor
STARK lookup balance** over `GoldilocksExt3`. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64) (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * starkErrTensor starkModel sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * (2 : ℝ) ^ 512) := by
  have h := soundness_verifyBatchTensorPrunedSponge_lookups s₀ sys B hδ hrate hplain hfixed
    hheightOk hN hNp htwo hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest64, Nat.cast_pow, Nat.cast_ofNat] at h

end ConcreteSpongeDigests

end Cryptix.CertiFRI.P3.GoldilocksExt3
