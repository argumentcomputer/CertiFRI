import CryptixProofs.CertiFRI.Qrom.CompactSingleQrom
import CryptixProofs.CertiFRI.Qrom.CompactZkSingleQrom
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti133
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkPresets
import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.ZkKeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImported
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed
import CryptixProofs.CertiFRI.P3.CompleteFinal

/-!
# Concrete Standard-QRO Soundness for 1-Shard Outer Compact Verifiers (`verifyCompactSingleBytes` & `verifyCompactZkBytes`)

Instantiates `stdQro_verifySingleMulti_fixedKeygen_concrete_uncond`,
`stdQro_verifySingleMulti_noFixed_concrete_uncond` (`Qrom/CompactSingleQrom.lean`), and
`stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond` (`Qrom/CompactZkSingleQrom.lean`) over
`Goldilocks^3` (`Fp3Model`) and 32-byte `Cryptix.CertiFRI.P3.Digest` (`|Digest| = 2 ^ 256`) for CertiFRI's
1-shard outer compact verifiers at ALL THREE 8-ary outer presets (`compact400KBBalanced`,
`compact400KBFast`, `ultraCompact400KBZk`) and **arbitrary `P : Profile`** (covering both
`Ix.Cert.MultiStark.OuterCompact.outerProfile` with `claims = 1` and Track C8's compiled outer
verifier with `claims = 4`).

## Contents

1. **Section 1 — 133-Bit Joint Multi-Arity PCS RBR (`doomedTensorMultiJoint` at `E = 133`, `D0 = 256`):**
   - `rbrSound_pcsTensorMultiJoint_johnson_log_of_profile_bits_minDeg` (sharp `d ≥ 256` bound from
     `logFinalPolyLen = 8`, clearing `Kmax = 32` — **zero static `hk` restriction**!).
   - 133-bit joint PCS RBR theorems for ALL THREE outer presets, BOTH transparent (`SupportedJ`)
     AND hiding (`SupportedZk`):
     - `compact400KBFast`: `θ = 75 / 256`, `L = 9`, `Hmax = 28` (`sys.maxLogDegree ≤ 24` transparent, `≤ 23` hiding).
     - `compact400KBBalanced`: `θ = 289 / 1024`, `L = 12`, `Hmax = 26` (`sys.maxLogDegree ≤ 22` transparent, `≤ 21` hiding).
     - `ultraCompact400KBZk`: `θ = 139 / 512`, `L = 18`, `Hmax = 23` (`sys.maxLogDegree ≤ 19` transparent, `≤ 18` hiding).
   - `roundErrJ1_le_133` and `roundErrJ1Zk_le_133`.

2. **Section 2 — Transparent 1-Shard Outer Compact (`verifyCompactSingleSpongeAccepts`):**
   - **Full-cap (`~61.7b` / `61.5b` / `61b` / `< 1`) pre-adversary honest classical keygen**
     driven directly by `P.keyChecksOneShardImported pre vkBytes T false true = true` for
     `pre ∈ {.balanced, .fast, .ultraZk}` (`stdQroFull_verifyCompactSingle_imported_checked`,
     `_61_5`, `_61`, `_61_5_sub_one`), yielding `OneShardStatementHoldsFieldPlain starkModel sys T P.bounds`
     (full fixed-column agreement with `T` + plain constraint satisfaction + lookup balance in the field).
   - **Full-cap (`~61.7b` / `61.5b` / `61b` / `< 1`) no-fixed** driven directly by
     `P.keyChecksOneShardNoFixed pre k true = true` (`stdQroFull_verifyCompactSingle_noFixed_checked`,
     `_61_5`, `_61`, `_61_5_sub_one`), yielding `OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds`.
   - **Tightened `64.0`-bit** concrete-bridge standard-QRO theorems (`≤ (7 / 8) * (M / 2^64)^2` and `< 1`)
     for `compact400KBBalanced` (`sys.maxLogDegree ≤ 22`), `compact400KBFast` (`sys.maxLogDegree ≤ 24`),
     and `ultraCompact400KBZk` (`sys.maxLogDegree ≤ 19`).

3. **Section 3 — Hiding 1-Shard Outer Compact (`verifyCompactZkSpongeAccepts`):**
   - **Full-cap (`~61.7b` / `61.5b` / `61b` / `< 1`) pre-adversary honest classical hiding keygen**
     driven directly by `P.zkKeyChecksSingleImported pre vkBytes T false true = true` for ANY
     `pre : HidingPreset` (`pre ∈ {.balanced, .fast, .ultra}`)
     (`stdQroFull_verifyCompactZk_imported_checked`, `_61_5`, `_61`, `_61_5_sub_one`), yielding
     `OneShardStatementHoldsFieldPlainFixedZk starkModel sys T` (full fixed-column agreement with `T`
     + plain constraint satisfaction + lookup balance in the field).
   - **Tightened `64.0`-bit** concrete-bridge standard-QRO hiding theorems (`≤ (7 / 8) * (M / 2^64)^2`
     and `< 1`) for `HidingPreset.balanced` (`sys.maxLogDegree ≤ 21`), `HidingPreset.fast`
     (`sys.maxLogDegree ≤ 23`), and `HidingPreset.ultra` (`sys.maxLogDegree ≤ 18`).

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero abstract
`SpongeDbBridge`, zero `CompInDomain`, zero `hAcc`, and zero `maxHeartbeats` overrides.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.PcsRbr
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.KeyChecked Cryptix.CertiFRI.P3.ZkKeyChecksSound

/-! ## 1. 133-Bit Joint Multi-Arity PCS RBR (`doomedTensorMultiJoint`, `D0 = 256`) -/

section JointMultiPcs133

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

/-- Profile-driven Tier-2 `E`-bit joint-agreement multi-arity Johnson `RbrSound` using the sharp
`d ≥ D0` (`D0 ≤ 2 ^ logFinalPolyLen`) Guruswami–Sudan bound (`curveListCoeff_le_of_ratio_minDeg`). -/
theorem rbrSound_pcsTensorMultiJoint_johnson_log_of_profile_bits_minDeg
    (E D0 lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ)
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (hD0 : 2 ≤ D0) (hD0_le : D0 ≤ 2 ^ params.logFinalPolyLen)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hKpos : 1 ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : ((D0 - 1) * (2 * D0 * q ^ 2 * p * 2 ^ lb + 2 * q ^ 3) +
        D0 ^ 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((D0 - 1) * D0 * (2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ E * 2 * Kmax *
      (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift (tensorCoordMulti params shape arities)
          ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ E) := by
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
    have hdj_D0 : D0 ≤ dj := by
      calc D0 ≤ 2 ^ params.logFinalPolyLen := hD0_le
        _ = 1 * 2 ^ params.logFinalPolyLen := (one_mul _).symm
        _ ≤ 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow _ 2 two_pos)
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
    have hnat2 := curveListCoeff_le_of_ratio_minDeg hD0 hdj_D0 hB2 hnj_eq hq_pos hgap_nat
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
      ((Goldilocks.order : ℝ) ^ 3) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ E * 2 * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        (2 * ((Kmax : ℝ) *
          ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax)) *
          (2 : ℝ) ^ E) =
        4 * (2 : ℝ) ^ E * 2 * (Kmax : ℝ) *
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
        Fintype.card Fp3Model) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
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
      Fintype.card Fp3Model / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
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

private theorem johnson_289_1024_balanced_le_133 :
    ((289 : ℝ) / 1024) ^ FriParams.compact400KBBalanced.numQueries /
      2 ^ FriParams.compact400KBBalanced.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.compact400KBBalanced]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

private theorem johnson_75_256_fast_le_133 :
    ((75 : ℝ) / 256) ^ FriParams.compact400KBFast.numQueries /
      2 ^ FriParams.compact400KBFast.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.compact400KBFast]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

private theorem johnson_139_512_ultraZk_le_133 :
    ((139 : ℝ) / 512) ^ FriParams.ultraCompact400KBZk.numQueries /
      2 ^ FriParams.ultraCompact400KBZk.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.ultraCompact400KBZk]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- **133-Bit Joint Multi-Arity Johnson `RbrSound` for `FriParams.compact400KBBalanced`**
(`θ = 289 / 1024`, `Hmax = 26`, `Kmax = 32` — zero static `hk` restriction!). -/
theorem rbrSound_pcsTensorMultiJoint_compact400KBBalanced_289_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBBalanced.logBlowup shape ≤ 26)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBBalanced.logFinalHeight =
      logMaxHeight FriParams.compact400KBBalanced.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBBalanced.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBBalanced shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBBalanced.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBBalanced shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBBalanced arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBBalanced shape arities)
          (289 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile_bits_minDeg 133 256 4 289 1024 8 37 10 26 32
      FriParams.compact400KBBalanced shape arities (by decide) (by decide) rfl (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_289_1024_balanced_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **133-Bit Joint Multi-Arity Johnson `RbrSound` for `FriParams.compact400KBFast`**
(`θ = 75 / 256`, `Hmax = 28`, `Kmax = 32` — zero static `hk` restriction!). -/
theorem rbrSound_pcsTensorMultiJoint_compact400KBFast_75_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBFast.logBlowup shape ≤ 28)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBFast.logFinalHeight =
      logMaxHeight FriParams.compact400KBFast.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBFast.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBFast shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBFast.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBFast shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBFast arities)
        (PcsRbr.doomedTensorMultiJoint P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBFast shape arities)
          (75 / 256) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile_bits_minDeg 133 256 4 75 256 6 29 7 28 32
      FriParams.compact400KBFast shape arities (by decide) (by decide) rfl (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_75_256_fast_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **133-Bit Joint Multi-Arity Johnson `RbrSound` for `FriParams.ultraCompact400KBZk`**
(`θ = 139 / 512`, `Hmax = 23`, `Kmax = 32` — zero static `hk` restriction!). -/
theorem rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_139_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.ultraCompact400KBZk.logBlowup shape ≤ 23)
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
          (139 / 512) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMultiJoint_johnson_log_of_profile_bits_minDeg 133 256 4 139 512 12 52 14 23 32
      FriParams.ultraCompact400KBZk shape arities (by decide) (by decide) rfl (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_139_512_ultraZk_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

section ShardJoint133

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
set_option maxRecDepth 4000 in
/-- Numeric round-error bound for single-shard transparent STARK + LogUp at `(3 / 4) / 2 ^ 133`. -/
theorem roundErrJ1_le_133 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hB : 4 * 2 ^ 133 * (L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ1 starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 133 := by positivity
  unfold roundErrJ1
  split_ifs with h0 h1 h2 h3
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (2 * itemBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (2 * itemBound sys B * lenBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hG
    push_cast at h ⊢; linarith
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h ⊢; linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
set_option maxRecDepth 4000 in
/-- Numeric round-error bound for single-shard hiding STARK + LogUp at `(3 / 4) / 2 ^ 133`. -/
theorem roundErrJ1Zk_le_133 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hB : 4 * 2 ^ 133 * (L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ1Zk starkModel sys B L (zetaBoundZkMasked sys) ((3 / 4 : ℝ) / 2 ^ 133) i ≤
      (3 / 4 : ℝ) / 2 ^ 133 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 133 := by positivity
  unfold roundErrJ1Zk
  split_ifs with h0 h1 h2 h3
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (2 * itemBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (2 * itemBound sys B * lenBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hG
    push_cast at h ⊢; linarith
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h ⊢; linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h ⊢; linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
theorem rbrSound_pcsTensorMultiJointJ_compact400KBBalanced_289_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 22)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (289 / 1024) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 26 :=
    hs.sup.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys; dsimp only at hfri; subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBBalanced_289_133 _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
theorem rbrSound_pcsTensorMultiJointJ_compact400KBFast_75_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 24)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (75 / 256) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 28 :=
    hs.sup.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys; dsimp only at hfri; subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBFast_75_133 _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
theorem rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk_139_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 19)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedJ starkModel sys v) :
    RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap)
          (139 / 512) (hs.sup.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorMultiJointJ_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.sup.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shape starkModel sys) ≤ 23 :=
    hs.sup.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys; dsimp only at hfri; subst hfri
  exact rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_139_133 _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
theorem rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced_289_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 21) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (289 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 26 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys; dsimp only at hfri; subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBBalanced_289_133 _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
theorem rbrSound_pcsTensorMultiJointJZk_compact400KBFast_75_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBFast) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 23) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (75 / 256)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 28 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys; dsimp only at hfri; subst hfri
  exact rbrSound_pcsTensorMultiJoint_compact400KBFast_75_133 _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

omit [Inhabited D] [DecidableEq D] in
theorem rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk_139_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 18) (prm : HidingParams)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (139 / 512)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorMultiJointJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num)
    v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 23 :=
    hs.height.trans (by rw [hlb]; omega)
  have hk := hs.cap
  cases sys; dsimp only at hfri; subst hfri
  exact rbrSound_pcsTensorMultiJoint_ultraCompact400KBZk_139_133 _ _ hmax
    (scheduleOfShape_pos hcap) hsum_eq hk

end ShardJoint133

end JointMultiPcs133

/-! ## 2. Transparent 1-Shard Outer Compact QROM (`verifyCompactSingleSpongeAccepts`) -/

section TransparentCompactQrom

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

private theorem shardPairs_heights_of_singleAccepts
    {s₀ : Digest} {sys : System Goldilocks Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a = true) :
    ∀ q ∈ shardPairs a.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at hacc
  have hshape : Stark.shapeOk sys a.proof = true := hacc.1.1
  have hh := heights_of_shapeOk hshape
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl
  intro q hq
  simp only [shardPairs, SAttemptPruned.preamble, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨⟨hdr, idx⟩, hmem, p, hp, rfl⟩ := hq
  have hhdr : hdr = ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ := by
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton, Prod.mk.injEq] at hmem
    exact hmem.1
  subst hhdr
  exact hh p hp

private theorem compactSingle_fixedKeygen_event_imp
    {P : Profile} {s₀ : Digest} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ d : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hw : k.wireOk = true) (hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true)
    (hks : k.toSystem = some sys) (hroot : k.preprocessedCommit = some #[d₀])
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (haccC : verifyCompactSingleSpongeAccepts P s₀ f
      (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true)
    (hnotP : ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
      (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
        pubBytes pfBytes).preamble) :
    let att := compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      pubBytes pfBytes
    verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) f att = true ∧
      CoveredPruned P.bounds.toBounds att ∧
      ¬ OneShardStatementHoldsField starkModel sys T P.bounds att.preamble := by
  have hdec_d : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d) :=
    Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d
  have hks_d : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem =
      some (sys.withFixedCommit d) :=
    Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot d
  obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC
  have hshape_eq : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape :=
    compactShape_keyWith k d
  rw [hshape_eq] at hver hcov
  have hhts : ∀ q ∈ shardPairs (compactSingleOf
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape pubBytes pfBytes).preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    have hh := shardPairs_heights_of_singleAccepts hver
    simpa only [System.withFixedCommit] using hh
  exact ⟨hver, hcov, fun hfield => hnotP (hfield.plain hplainC hT hhts)⟩

private theorem compactSingle_fixedKeygen_core
    (P : Profile) (s₀ : Digest) (k : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
    (hshards1 : P.bounds.shards = 1) {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape starkModel (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel sys P.bounds.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : Digest → ℕ →
      QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : Digest →
      SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
        verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
          (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
          (output d a).1 (output d a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
            (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output d a).1 (output d a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
          verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output d a).1 (output d a).2).preamble)
          (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : Digest →
      SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun d a => compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      (output d a).1 (output d a).2
  have hmain := stdQro_verifySingleMulti_fixedKeygen_concrete_uncond s₀ sys T hcap θ P.bounds
    hplain hfixed hheightOk htwo hshards1.ge hN hNp hlb hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
          verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output d a).1 (output d a).2).preamble)
          (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (singleSpongeOracle sys P.bounds.toBounds H) (attempt d a) = true ∧
          CoveredPruned P.bounds.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsField starkModel sys T P.bounds (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    exact compactSingle_fixedKeygen_event_imp hw hck_def hks hroot hplainC hT ha.1 ha.2
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

private theorem compactSingle_noFixed_core
    (P : Profile) (s₀ : Digest) (vkBytes : ByteArray) (k : Key) (sys : System Goldilocks Digest)
    (θ : ℝ)
    (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys) (hw : k.wireOk = true)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
    (hshards1 : P.bounds.shards = 1) {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape starkModel sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti starkModel sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel sys P.bounds.toBounds L εpcs i ≤ εmax)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    {advU : ℕ →
      QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ j, IsUnitary (advU j))
    {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
          vkBytes (output a).1 (output a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlain starkModel sys
            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
            (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)] :
    (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            vkBytes (output a).1 (output a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys
              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
              (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
          (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun a => compactSingleOf k.compactShape (output a).1 (output a).2
  have hmain := stdQro_verifySingleMulti_noFixed_concrete_uncond s₀ sys hcap θ P.bounds
    hplain hfixed hheightOk hnf htwo hshards1.ge hN hNp hlb hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hAdvU hψ0 Q Nv hNv attempt
  have hT_empty : fixedTraceOk sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) = true := by
    refine Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.fixedTraceOk_emptyTrace hnf ?_
    unfold Key.toSystem Key.buildSystem at hks
    split_ifs at hks
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hks
    simp [(Key.wireOk_spec hw).indices_size]
  have hmono :
      (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            vkBytes (output a).1 (output a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys
              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
              (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
          (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys
            (singleSpongeOracle sys P.bounds.toBounds H) (attempt a) = true ∧
          CoveredPruned P.bounds.toBounds (attempt a) ∧
          ¬ OneShardStatementHoldsField starkModel sys
              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (attempt a).preamble)
          (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    obtain ⟨haccC, hnotP⟩ := ha
    obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactSingleSpongeAccepts_spec hdec hks haccC
    refine ⟨hver, hcov, fun hfield => hnotP ?_⟩
    exact hfield.plain hplainC hT_empty (shardPairs_heights_of_singleAccepts hver)
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Full-cap (`~61.7`-bit) Pre-Adversary Honest Classical Keygen Standard-QRO Soundness for
Transparent 1-Shard Outer Compact Proofs (`verifyCompactSingleSpongeAccepts`)** driven directly by
`P.keyChecksOneShardImported pre vkBytes T false true = true` for ANY outer preset
`pre ∈ {.balanced, .fast, .ultraZk}` and ANY profile `P` (covering `claims = 1` and `claims = 4`).
Yields **`OneShardStatementHoldsFieldPlain starkModel sys T P.bounds`** (full fixed-column
agreement with `T`, plain constraint satisfaction on every row, and lookup balance in the field)! -/
theorem stdQroFull_verifyCompactSingle_imported_checked
    {P : Profile} (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfriP, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨k, sys, hdec, hks, Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hNv output _
  by_cases hfriEq : sys.fri = P.fri
  · have hlb4 : sys.fri.logBlowup = 4 := by
      rcases hpre with rfl | rfl | rfl
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_balanced hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_fast hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_ultraZk hfriP))
    have hdeg31 : sys.maxLogDegree + sys.fri.logBlowup ≤ 31 := by
      rw [Key.toSystem_maxLogDegree hks, hlb4]; decide
    have hmain :
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      rcases hpre with rfl | rfl | rfl
      · have hfri : sys.fri = FriParams.compact400KBBalanced := hfriEq.trans (Preset.friOk_balanced hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact compactSingle_fixedKeygen_core P s₀ k sys T (77 / 256) hw hck hks hroot hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d)
            hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.compact400KBFast := hfriEq.trans (Preset.friOk_fast hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact compactSingle_fixedKeygen_core P s₀ k sys T (79 / 256) hw hck hks hroot hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d)
            hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.ultraCompact400KBZk := hfriEq.trans (Preset.friOk_ultraZk hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact compactSingle_fixedKeygen_core P s₀ k sys T (37 / 128) hw hck hks hroot hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d)
            hfri hcap (by rw [← hlb]; exact hdeg31) v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 10 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
    refine hmain.trans_eq ?_; ring
  · -- If `sys.fri ≠ P.fri`, `verifyCompactSingleSpongeAccepts` always returns `false`, so prob = 0.
    have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
      rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default (FixedKeygen.fixedRoot sys T),
        Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
      exact hck
    have h0 :
        (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)
            (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
          verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output d a).1 (output d a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith
          (Key.wireOk_spec hw) hck_def (singleFixedRootH s₀ sys T P.bounds.toBounds H)
        have hks_d := Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot
          (singleFixedRootH s₀ sys T P.bounds.toBounds H)
        exact hfriEq (verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Clean `61.5`-bit & `< 1` corollaries for `stdQroFull_verifyCompactSingle_imported_checked`**
whenever `(Q + Nv + 2 * NT) ^ 2 ≤ 2 ^ 123`. -/
theorem stdQro61_5_verifyCompactSingle_imported_checked
    {P : Profile} (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨k, sys, hdec, hks, hkw, hmain⟩ :=
    stdQroFull_verifyCompactSingle_imported_checked pre hpre hchk
  refine ⟨k, sys, hdec, hks, hkw, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv output _
  exact (hmain s₀ fslots slots width hfslots hslots hwidth hAdvU hψ0 Q Nv hNv output).trans
    (fullCap_qrom_bound_61_5_fixed hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Full-cap (`~61.7`-bit) No-Fixed Standard-QRO Soundness for Transparent 1-Shard Outer Compact
Proofs (`verifyCompactSingleSpongeAccepts`)** driven directly by
`P.keyChecksOneShardNoFixed pre k true = true` for ANY outer preset `pre ∈ {.balanced, .fast,
.ultraZk}` and ANY profile `P` (covering `claims = 1` and `claims = 4`). -/
theorem stdQroFull_verifyCompactSingle_noFixed_checked
    {P : Profile} (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ j, IsUnitary (advU j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)],
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨sys, hks, hw, -, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfriP, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨sys, hks, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hNv output _
  by_cases hfriEq : sys.fri = P.fri
  · have hlb4 : sys.fri.logBlowup = 4 := by
      rcases hpre with rfl | rfl | rfl
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_balanced hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_fast hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_ultraZk hfriP))
    have hdeg31 : sys.maxLogDegree + sys.fri.logBlowup ≤ 31 := by
      rw [Key.toSystem_maxLogDegree hks, hlb4]; decide
    have hmain :
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      rcases hpre with rfl | rfl | rfl
      · have hfri : sys.fri = FriParams.compact400KBBalanced := hfriEq.trans (Preset.friOk_balanced hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact compactSingle_noFixed_core P s₀ vkBytes k sys (77 / 256) hdec hks hw hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hnf hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.compact400KBFast := hfriEq.trans (Preset.friOk_fast hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact compactSingle_noFixed_core P s₀ vkBytes k sys (79 / 256) hdec hks hw hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hnf hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.ultraCompact400KBZk := hfriEq.trans (Preset.friOk_ultraZk hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact compactSingle_noFixed_core P s₀ vkBytes k sys (37 / 128) hdec hks hw hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfri hcap
            (by rw [← hlb]; exact hdeg31) v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 10 hB hG hC hZ) hnf hAdvU hψ0 Q Nv hNv output
    refine hmain.trans_eq ?_; ring
  · have h0 :
        (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
            (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            vkBytes (output a).1 (output a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys
              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
              (compactSingleOf k.compactShape (output a).1 (output a).2).preamble) := fun ⟨haccC, _⟩ =>
        hfriEq (verifyCompactSingleSpongeAccepts_spec hdec hks haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Clean `61.5`-bit corollary for `stdQroFull_verifyCompactSingle_noFixed_checked`**
whenever `(Q + Nv) ^ 2 ≤ 2 ^ 123`. -/
theorem stdQro61_5_verifyCompactSingle_noFixed_checked
    {P : Profile} (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ j, IsUnitary (advU j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ} (_hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)],
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨sys, hks, hmain⟩ := stdQroFull_verifyCompactSingle_noFixed_checked pre hpre hdec hchk
  refine ⟨sys, hks, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv output _
  exact (hmain s₀ fslots slots width hfslots hslots hwidth hAdvU hψ0 Q Nv hNv output).trans
    (fullCap_qrom_bound_61_5 hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Full-cap (`~61.7`-bit) Pre-Adversary Honest Classical Keygen Standard-QRO Soundness for
Transparent 1-Shard `logBlowup = 5` Outer Compact Proofs (`verifyCompactSingleSpongeAccepts`)**
driven directly by `P.keyChecksOneShardImported pre vkBytes T false true = true` for ANY `lb = 5`
outer preset `pre ∈ {.balancedLb5, .fastLb5, .ultraZkLb5}` and ANY profile `P` (covering
`claims = 1` and `claims = 4`). -/
theorem stdQroFull_verifyCompactSingle_lb5_imported_checked
    {P : Profile} (pre : Preset)
    (hpre : pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5)
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfriP, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨k, sys, hdec, hks, Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hNv output _
  by_cases hfriEq : sys.fri = P.fri
  · have hlb5 : sys.fri.logBlowup = 5 := by
      rcases hpre with rfl | rfl | rfl
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_balancedLb5 hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_fastLb5 hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_ultraZkLb5 hfriP))
    have hdeg31 : sys.maxLogDegree + sys.fri.logBlowup ≤ 31 := by
      rw [Key.toSystem_maxLogDegree hks, hlb5]; decide
    have hdeg5 : sys.maxLogDegree + 5 ≤ 31 := by rw [← hlb5]; exact hdeg31
    have hmain :
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      rcases hpre with rfl | rfl | rfl
      · have hfri : sys.fri = FriParams.compact400KBBalancedLb5 :=
          hfriEq.trans (Preset.friOk_balancedLb5 hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        exact compactSingle_fixedKeygen_core P s₀ k sys T (109 / 512) hw hck hks hroot hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb5]; norm_num) (L := 12) (by rw [hlb5]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalancedLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalancedLb5
            (sys.withFixedCommit d) hfri hcap hdeg5 v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 12 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.compact400KBFastLb5 :=
          hfriEq.trans (Preset.friOk_fastLb5 hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        exact compactSingle_fixedKeygen_core P s₀ k sys T (109 / 512) hw hck hks hroot hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb5]; norm_num) (L := 12) (by rw [hlb5]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFastLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFastLb5
            (sys.withFixedCommit d) hfri hcap hdeg5 v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 12 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.ultraCompact400KBZkLb5 :=
          hfriEq.trans (Preset.friOk_ultraZkLb5 hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        exact compactSingle_fixedKeygen_core P s₀ k sys T (27 / 128) hw hck hks hroot hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb5]; norm_num) (L := 13) (by rw [hlb5]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZkLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZkLb5
            (sys.withFixedCommit d) hfri hcap hdeg5 v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 13 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
    refine hmain.trans_eq ?_; ring
  · have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
      rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default (FixedKeygen.fixedRoot sys T),
        Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
      exact hck
    have h0 :
        (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)
            (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
              (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
          verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output d a).1 (output d a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith
          (Key.wireOk_spec hw) hck_def (singleFixedRootH s₀ sys T P.bounds.toBounds H)
        have hks_d := Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot
          (singleFixedRootH s₀ sys T P.bounds.toBounds H)
        exact hfriEq (verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Clean `61.5`-bit corollary for `stdQroFull_verifyCompactSingle_lb5_imported_checked`**
whenever `(Q + Nv + 2 * NT) ^ 2 ≤ 2 ^ 123`. -/
theorem stdQro61_5_verifyCompactSingle_lb5_imported_checked
    {P : Profile} (pre : Preset)
    (hpre : pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5)
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ} (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨k, sys, hdec, hks, hkw, hmain⟩ :=
    stdQroFull_verifyCompactSingle_lb5_imported_checked pre hpre hchk
  refine ⟨k, sys, hdec, hks, hkw, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv output _
  exact (hmain s₀ fslots slots width hfslots hslots hwidth hAdvU hψ0 Q Nv hNv output).trans
    (fullCap_qrom_bound_61_5_fixed hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Full-cap (`~61.7`-bit) No-Fixed Standard-QRO Soundness for Transparent 1-Shard `logBlowup = 5`
Outer Compact Proofs (`verifyCompactSingleSpongeAccepts`)** driven directly by
`P.keyChecksOneShardNoFixed pre k true = true` for ANY `lb = 5` outer preset
`pre ∈ {.balancedLb5, .fastLb5, .ultraZkLb5}` and ANY profile `P`. -/
theorem stdQroFull_verifyCompactSingle_lb5_noFixed_checked
    {P : Profile} (pre : Preset)
    (hpre : pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5)
    {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ j, IsUnitary (advU j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)],
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨sys, hks, hw, -, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfriP, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  refine ⟨sys, hks, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hNv output _
  by_cases hfriEq : sys.fri = P.fri
  · have hlb5 : sys.fri.logBlowup = 5 := by
      rcases hpre with rfl | rfl | rfl
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_balancedLb5 hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_fastLb5 hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_ultraZkLb5 hfriP))
    have hdeg31 : sys.maxLogDegree + sys.fri.logBlowup ≤ 31 := by
      rw [Key.toSystem_maxLogDegree hks, hlb5]; decide
    have hdeg5 : sys.maxLogDegree + 5 ≤ 31 := by rw [← hlb5]; exact hdeg31
    have hmain :
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      rcases hpre with rfl | rfl | rfl
      · have hfri : sys.fri = FriParams.compact400KBBalancedLb5 :=
          hfriEq.trans (Preset.friOk_balancedLb5 hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        exact compactSingle_noFixed_core P s₀ vkBytes k sys (109 / 512) hdec hks hw hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb5]; norm_num) (L := 12) (by rw [hlb5]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalancedLb5]; omega) hwidth
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalancedLb5
            sys hfri hcap hdeg5 v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 12 hB hG hC hZ) hnf hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.compact400KBFastLb5 :=
          hfriEq.trans (Preset.friOk_fastLb5 hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        exact compactSingle_noFixed_core P s₀ vkBytes k sys (109 / 512) hdec hks hw hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb5]; norm_num) (L := 12) (by rw [hlb5]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFastLb5]; omega) hwidth
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFastLb5
            sys hfri hcap hdeg5 v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 12 hB hG hC hZ) hnf hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.ultraCompact400KBZkLb5 :=
          hfriEq.trans (Preset.friOk_ultraZkLb5 hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        exact compactSingle_noFixed_core P s₀ vkBytes k sys (27 / 128) hdec hks hw hcap
          hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb5]; norm_num) (L := 13) (by rw [hlb5]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZkLb5]; omega) hwidth
          (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZkLb5
            sys hfri hcap hdeg5 v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 13 hB hG hC hZ) hnf hAdvU hψ0 Q Nv hNv output
    refine hmain.trans_eq ?_; ring
  · have h0 :
        (∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
            (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
            vkBytes (output a).1 (output a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys
              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
              (compactSingleOf k.compactShape (output a).1 (output a).2).preamble) := fun ⟨haccC, _⟩ =>
        hfriEq (verifyCompactSingleSpongeAccepts_spec hdec hks haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Clean `61.5`-bit corollary for `stdQroFull_verifyCompactSingle_lb5_noFixed_checked`**
whenever `(Q + Nv) ^ 2 ≤ 2 ^ 123`. -/
theorem stdQro61_5_verifyCompactSingle_lb5_noFixed_checked
    {P : Profile} (pre : Preset)
    (hpre : pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5)
    {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ j, IsUnitary (advU j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ} (_hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)],
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨sys, hks, hmain⟩ := stdQroFull_verifyCompactSingle_lb5_noFixed_checked pre hpre hdec hchk
  refine ⟨sys, hks, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv output _
  exact (hmain s₀ fslots slots width hfslots hslots hwidth hAdvU hψ0 Q Nv hNv output).trans
    (fullCap_qrom_bound_61_5 hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Tightened `64.0`-bit Concrete-Bridge Standard-QRO Soundness (Pre-Adversary Honest Keygen)
for 1-Shard Transparent `compact400KBBalanced`** (`sys.maxLogDegree ≤ 22`, `θ = 289 / 1024`,
`L = 12`, zero static `hk`, `Q + Nv + 2 * NT ≤ 2 ^ 64`). -/
theorem stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hdeg : sys.maxLogDegree ≤ 22)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 133 * (12 * (2 * itemBound sys B.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (12 * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (12 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (12 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOk sys T = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SingleSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootH s₀ sys T B.toBounds H
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (singleSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        CoveredPruned B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsField starkModel sys T B (attempt d a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SingleSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootH s₀ sys T B.toBounds H
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (singleSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          CoveredPruned B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsField starkModel sys T B (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (stdQro_verifySingleMulti_fixedKeygen_concrete_uncond s₀ sys T hcap (289 / 1024) B
    hplain hfixed hheightOk (by rw [hlb]; omega) hshards1.ge hN hNp (by omega)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12) (by rw [hlb]; norm_num)
    (by positivity) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced_289_133
      (sys.withFixedCommit d) hfri hcap hdeg v hs)
    (roundErrJ1_le_133 sys B.toBounds 12 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv attempt).trans
    (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Tightened `64.0`-bit Concrete-Bridge Standard-QRO Soundness (Pre-Adversary Honest Keygen)
for 1-Shard Transparent `compact400KBFast`** (`sys.maxLogDegree ≤ 24`, `θ = 75 / 256`, `L = 9`,
zero static `hk`, `Q + Nv + 2 * NT ≤ 2 ^ 64`). -/
theorem stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hdeg : sys.maxLogDegree ≤ 24)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 133 * (9 * (2 * itemBound sys B.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (9 * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOk sys T = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SingleSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootH s₀ sys T B.toBounds H
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (singleSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        CoveredPruned B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsField starkModel sys T B (attempt d a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SingleSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootH s₀ sys T B.toBounds H
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (singleSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          CoveredPruned B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsField starkModel sys T B (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (stdQro_verifySingleMulti_fixedKeygen_concrete_uncond s₀ sys T hcap (75 / 256) B
    hplain hfixed hheightOk (by rw [hlb]; omega) hshards1.ge hN hNp (by omega)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast_75_133
      (sys.withFixedCommit d) hfri hcap hdeg v hs)
    (roundErrJ1_le_133 sys B.toBounds 9 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv attempt).trans
    (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Tightened `64.0`-bit Concrete-Bridge Standard-QRO Soundness (Pre-Adversary Honest Keygen)
for 1-Shard Transparent `ultraCompact400KBZk`** (`sys.maxLogDegree ≤ 19`, `θ = 139 / 512`,
`L = 18`, zero static `hk`, `Q + Nv + 2 * NT ≤ 2 ^ 64`). -/
theorem stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hdeg : sys.maxLogDegree ≤ 19)
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 133 * (18 * (2 * itemBound sys B.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (18 * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOk sys T = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SingleSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootH s₀ sys T B.toBounds H
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (singleSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        CoveredPruned B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsField starkModel sys T B (attempt d a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SingleSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootH s₀ sys T B.toBounds H
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (singleSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          CoveredPruned B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsField starkModel sys T B (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (stdQro_verifySingleMulti_fixedKeygen_concrete_uncond s₀ sys T hcap (139 / 512) B
    hplain hfixed hheightOk (by rw [hlb]; omega) hshards1.ge hN hNp (by omega)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk_139_133
      (sys.withFixedCommit d) hfri hcap hdeg v hs)
    (roundErrJ1_le_133 sys B.toBounds 18 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv attempt).trans
    (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

end TransparentCompactQrom

/-! ## 3. Hiding 1-Shard Outer Compact QROM (`verifyCompactZkSpongeAccepts`) -/

section HidingCompactQrom

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

private theorem compactZk_fixedKeygen_event_imp
    {P : Profile} {s₀ : Digest} {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ d : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true)
    (hks : k.toSystem = some sys) (hroot : k.key.preprocessedCommit = some #[d₀])
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (haccC : verifyCompactZkSpongeAccepts P s₀ f
      (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true)
    (hnotP : ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
      (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes).preamble) :
    let att := Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes
    verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d)
        k.hidingParams Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed f att = true ∧
      SingleCoveredZk P.bounds.toBounds att ∧
      ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T att.preamble := by
  have hdec_d : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d) :=
    Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d
  have hks_d : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) :=
    Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith hks hroot d
  obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactZkSpongeAccepts_spec hdec_d hks_d haccC
  have hshape_eq : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).compactShape =
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape :=
    compactShape_zkKeyWith k d
  have hhp_eq : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).hidingParams = k.hidingParams := rfl
  rw [hshape_eq] at hver hcov
  rw [hhp_eq] at hver
  exact ⟨hver, hcov, fun hfield => hnotP (hfield.plain hplainC)⟩

private theorem compactZk_fixedKeygen_core
    (P : Profile) (s₀ : Digest) (k : ZkKey) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel (sys.withFixedCommit d) k.hidingParams v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk starkModel (sys.withFixedCommit d) k.hidingParams)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel (sys.withFixedCommit d) k.hidingParams hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel sys P.bounds.toBounds L (zetaBoundZkMasked sys) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {advU : Digest → ℕ →
      QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : Digest →
      SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootZkH sys T k.hidingParams
          Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
        verifyCompactZkSpongeAccepts P s₀
          (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
          (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
          (output d a).1 (output d a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
              (output d a).1 (output d a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T k.hidingParams
            Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
          verifyCompactZkSpongeAccepts P s₀
            (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output d a).1 (output d a).2).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : Digest →
      SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest Cryptix.CertiFRI.P3.DomainSep.Salt :=
    fun d a => Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape (output d a).1 (output d a).2
  have hmain := stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond s₀ sys T k.hidingParams
    Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed
    Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk hcap θ P.bounds
    hplain hfixed hheightOk htwo hN hNp hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T k.hidingParams
            Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
          verifyCompactZkSpongeAccepts P s₀
            (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output d a).1 (output d a).2).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T k.hidingParams
            Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d)
            k.hidingParams Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed
            (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H) (attempt d a) = true ∧
          SingleCoveredZk P.bounds.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    exact compactZk_fixedKeygen_event_imp hw hrw hml hck_def hks hroot hplainC ha.1 ha.2
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Full-cap (`~61.7`-bit) Pre-Adversary Honest Classical Hiding Keygen Standard-QRO Soundness
for 1-Shard Hiding Outer Compact Proofs (`verifyCompactZkSpongeAccepts`)** driven directly by
`P.zkKeyChecksSingleImported pre vkBytes T false true = true` for ANY `pre : HidingPreset`
(`pre ∈ {.balanced, .fast, .ultra}`) and ANY profile `P` (covering `claims = 1` and `claims = 4`).
Yields **`OneShardStatementHoldsFieldPlainFixedZk starkModel sys T`** (full fixed-column
agreement with `T`, plain constraint satisfaction on every row, and lookup balance in the field)! -/
theorem stdQroFull_verifyCompactZk_imported_checked
    {P : Profile} (pre : HidingPreset)
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    ∃ k sys, decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
              (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
                (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  refine ⟨k, sys, H.hdec, H.hks,
    Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self H.hroot, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hNv output _
  have hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds) := by
    obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys P.bounds
    exact ⟨hc, hl, hs, hcl, hm, hlen⟩
  have hlb30 : pre.fri.logBlowup ≤ 30 := by cases pre <;> decide
  have hmaxLb : sys.maxLogDegree + 1 + pre.fri.logBlowup ≤ 31 :=
    ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem H.hks H.hlb hlb30
  by_cases hfriEq : sys.fri = P.fri
  · have hmain :
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H_or : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H_or)
                (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H_or (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      cases pre with
      | ultra =>
        have hfri : sys.fri = FriParams.ultraCompact400KBZk := hfriEq.trans (H.hfriP.trans fri_ultra)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 5 ≤ 31 := hmaxLb
        exact compactZk_fixedKeygen_core P s₀ k sys T (37 / 128) H.hw H.hrw H.hml H.hck H.hks
          H.hroot H.hcap H.hplain (H.hplainC rfl) H.hfixed H.hheightOk
          (by rw [hlb]; exact hmaxLb'.trans (by decide))
          hN H.hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10)
          (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 10 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | balanced =>
        have hfri : sys.fri = FriParams.compact400KBBalanced := hfriEq.trans (H.hfriP.trans fri_balanced)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 5 ≤ 31 := hmaxLb
        exact compactZk_fixedKeygen_core P s₀ k sys T (77 / 256) H.hw H.hrw H.hml H.hck H.hks
          H.hroot H.hcap H.hplain (H.hplainC rfl) H.hfixed H.hheightOk
          (by rw [hlb]; exact hmaxLb'.trans (by decide))
          hN H.hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8)
          (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced
            (sys.withFixedCommit d) hfri H.hcap (Nat.le_succ_of_le hmaxLb') k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 8 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | fast =>
        have hfri : sys.fri = FriParams.compact400KBFast := hfriEq.trans (H.hfriP.trans fri_fast)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 5 ≤ 31 := hmaxLb
        exact compactZk_fixedKeygen_core P s₀ k sys T (79 / 256) H.hw H.hrw H.hml H.hck H.hks
          H.hroot H.hcap H.hplain (H.hplainC rfl) H.hfixed H.hheightOk
          (by rw [hlb]; exact hmaxLb'.trans (by decide))
          hN H.hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8)
          (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast
            (sys.withFixedCommit d) hfri H.hcap (Nat.le_succ_of_le hmaxLb') k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 8 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | ultraLb5 =>
        have hfri : sys.fri = FriParams.ultraCompact400KBZkLb5 :=
          hfriEq.trans (H.hfriP.trans fri_ultraLb5)
        have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 1 + 5 ≤ 31 := hmaxLb
        exact compactZk_fixedKeygen_core P s₀ k sys T (27 / 128) H.hw H.hrw H.hml H.hck H.hks
          H.hroot H.hcap H.hplain (H.hplainC rfl) H.hfixed H.hheightOk
          (by rw [hlb]; exact hmaxLb'.trans (by decide))
          hN H.hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13)
          (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZkLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZkLb5
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 13 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | balancedLb5 =>
        have hfri : sys.fri = FriParams.compact400KBBalancedLb5 :=
          hfriEq.trans (H.hfriP.trans fri_balancedLb5)
        have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 1 + 5 ≤ 31 := hmaxLb
        exact compactZk_fixedKeygen_core P s₀ k sys T (109 / 512) H.hw H.hrw H.hml H.hck H.hks
          H.hroot H.hcap H.hplain (H.hplainC rfl) H.hfixed H.hheightOk
          (by rw [hlb]; exact hmaxLb'.trans (by decide))
          hN H.hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12)
          (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalancedLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalancedLb5
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 12 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | fastLb5 =>
        have hfri : sys.fri = FriParams.compact400KBFastLb5 :=
          hfriEq.trans (H.hfriP.trans fri_fastLb5)
        have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 1 + 5 ≤ 31 := hmaxLb
        exact compactZk_fixedKeygen_core P s₀ k sys T (109 / 512) H.hw H.hrw H.hml H.hck H.hks
          H.hroot H.hcap H.hplain (H.hplainC rfl) H.hfixed H.hheightOk
          (by rw [hlb]; exact hmaxLb'.trans (by decide))
          hN H.hNp (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12)
          (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFastLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFastLb5
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 12 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
    refine hmain.trans_eq ?_; ring
  · have hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true := by
      rw [Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.zkKeyWith_check k default
          (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T),
        Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self H.hroot]
      exact H.hck
    have h0 :
        (∑ H_or : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H_or)
              (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)
            (runWithOracle H_or (advU (singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or))
              (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H_or _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let d := singleFixedRootZkH sys T k.hidingParams Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or
          verifyCompactZkSpongeAccepts P s₀
            (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H_or)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output d a).1 (output d a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output d a).1 (output d a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith H.hw H.hrw H.hml
          hck_def (singleFixedRootZkH sys T k.hidingParams
            Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or)
        have hks_d := Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith H.hks H.hroot
          (singleFixedRootZkH sys T k.hidingParams
            Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H_or)
        exact hfriEq (verifyCompactZkSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Clean `61.5`-bit corollary for `stdQroFull_verifyCompactZk_imported_checked`**
whenever `(Q + Nv + 2 * NT) ^ 2 ≤ 2 ^ 123`. -/
theorem stdQro61_5_verifyCompactZk_imported_checked
    {P : Profile} (pre : HidingPreset)
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    ∃ k sys, decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
              (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
                (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨k, sys, hdec, hks, hkw, hmain⟩ := stdQroFull_verifyCompactZk_imported_checked pre hchk
  refine ⟨k, sys, hdec, hks, hkw, ?_⟩
  intro s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0 Q Nv hQ hNv output _
  exact (hmain s₀ fslots slots width hfslots hslots hwidth hAdvU hψ0 Q Nv hNv output).trans
    (fullCap_qrom_bound_61_5_fixed hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Tightened `64.0`-bit Concrete-Bridge Standard-QRO Soundness (Pre-Adversary Honest Hiding
Keygen) for 1-Shard Hiding `compact400KBBalanced`** (`sys.maxLogDegree ≤ 21`, `θ = 289 / 1024`,
`L = 12`, zero static `hk`, `Q + Nv + 2 * NT ≤ 2 ^ 64`). -/
theorem stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond
    {sw : ℕ} {S : Type}
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (prm : HidingParams) (ι : S → Vector Fp3Model sw) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hdeg : sys.maxLogDegree ≤ 21)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 133 * (12 * (2 * itemBound sys B.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (12 * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (12 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (12 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueriesZk starkModel sys T ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S)
    [∀ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootZkH sys T prm σ B.toBounds H
        verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
        SingleCoveredZk B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SingleZkSpongeQuery sys prm sw B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T prm σ B.toBounds H
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
          SingleCoveredZk B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T prm σ B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond s₀ sys T prm ι σ hcap
    (289 / 1024) B hplain hfixed hheightOk (by rw [hlb]; omega) hN hNp
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12) (by rw [hlb]; norm_num)
    (by positivity) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced_289_133
      (sys.withFixedCommit d) hfri hcap hdeg prm v hs)
    (roundErrJ1Zk_le_133 sys B.toBounds 12 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv attempt).trans
    (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Tightened `64.0`-bit Concrete-Bridge Standard-QRO Soundness (Pre-Adversary Honest Hiding
Keygen) for 1-Shard Hiding `compact400KBFast`** (`sys.maxLogDegree ≤ 23`, `θ = 75 / 256`, `L = 9`,
zero static `hk`, `Q + Nv + 2 * NT ≤ 2 ^ 64`). -/
theorem stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond
    {sw : ℕ} {S : Type}
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (prm : HidingParams) (ι : S → Vector Fp3Model sw) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hdeg : sys.maxLogDegree ≤ 23)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 133 * (9 * (2 * itemBound sys B.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (9 * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (9 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (9 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueriesZk starkModel sys T ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S)
    [∀ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootZkH sys T prm σ B.toBounds H
        verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
        SingleCoveredZk B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SingleZkSpongeQuery sys prm sw B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T prm σ B.toBounds H
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
          SingleCoveredZk B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T prm σ B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond s₀ sys T prm ι σ hcap
    (75 / 256) B hplain hfixed hheightOk (by rw [hlb]; omega) hN hNp
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
    (by positivity) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast_75_133
      (sys.withFixedCommit d) hfri hcap hdeg prm v hs)
    (roundErrJ1Zk_le_133 sys B.toBounds 9 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv attempt).trans
    (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Tightened `64.0`-bit Concrete-Bridge Standard-QRO Soundness (Pre-Adversary Honest Hiding
Keygen) for 1-Shard Hiding `ultraCompact400KBZk`** (`sys.maxLogDegree ≤ 18`, `θ = 139 / 512`,
`L = 18`, zero static `hk`, `Q + Nv + 2 * NT ≤ 2 ^ 64`). -/
theorem stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond
    {sw : ℕ} {S : Type}
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (prm : HidingParams) (ι : S → Vector Fp3Model sw) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hdeg : sys.maxLogDegree ≤ 18)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hB : 4 * 2 ^ 133 * (18 * (2 * itemBound sys B.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 133 * (18 * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 133 * (18 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (18 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (hT : fixedTraceOkZk sys T = true)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d j, IsUnitary (advU d j))
    {ψ0 : QState (SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueriesZk starkModel sys T ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      SingleZkSpongeQuery sys prm sw B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S)
    [∀ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := singleFixedRootZkH sys T prm σ B.toBounds H
        verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
        SingleCoveredZk B.toBounds (attempt d a) ∧
        ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SingleZkSpongeQuery sys prm sw B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SingleZkSpongeQuery sys prm sw B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := singleFixedRootZkH sys T prm σ B.toBounds H
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (singleZkSpongeOracle sys prm sw B.toBounds H) (attempt d a) = true ∧
          SingleCoveredZk B.toBounds (attempt d a) ∧
          ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T (attempt d a).preamble)
          (runWithOracle H (advU (singleFixedRootZkH sys T prm σ B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond s₀ sys T prm ι σ hcap
    (139 / 512) B hplain hfixed hheightOk (by rw [hlb]; omega) hN hNp
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
    (by positivity) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk_139_133
      (sys.withFixedCommit d) hfri hcap hdeg prm v hs)
    (roundErrJ1Zk_le_133 sys B.toBounds 18 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv attempt).trans
    (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

end HidingCompactQrom

end Cryptix.CertiFRI.P3.GoldilocksExt3
