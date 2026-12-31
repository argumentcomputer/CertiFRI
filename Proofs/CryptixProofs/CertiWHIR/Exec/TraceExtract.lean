/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract.lean
  -----------------------------------------------------
  CertiWHIR Certification Closure — Boundary 1 Top-Level Module:
  1. Concrete numerical non-WHIR soundness error bounds over `ℝ` (`Fp^5`, `|Fp^5| > (2^63)^5 = 2^315`) for
     `Hop 3` (`CoreChipAir` v2) and `Hop 4`/`4a`/`4b` (`WhirVerAir`, Transparent & Hiding ZK),
     proving total non-WHIR AIR/GKR/LogUp/Shift/Mask error is `< 2^-256 = (2^-128)^2 ≪ 2^-200` for ALL
     `5 ≤ m ≤ 27` (completely dominated by WHIR's `2^-128` PQ QROM-Q1 floor!).
  2. End-to-End Boundary 1 + PQ QROM-Q1 Composition Theorems:
     - `hop3_qrom_end_to_end_soundness` (`verifyBoundHop3TransparentForProgWith` → `WhirForgeTransparentGen`
       ∨ `BadCoreAirTransTranscript` ∨ `BatchVerifierV7` acceptance),
     - `hop4_transparent_qrom_end_to_end_soundness` & `hop4_transparent_qrom_implies_verifyBoundHop3Transparent`
       (`verifyBoundHop4TransparentForWhirVerWith` → `WhirForgeTransparentGen` ∨ `BadWhirVerAirTransTranscript`
       ∨ `DagSatisfied ∧ runWhirVerFsm = some true` → `Hop 3` acceptance),
     - `hop4_zk_qrom_end_to_end_soundness`, `prod_hop4_zk_qrom_end_to_end_soundness`,
       `prod_hop4_zk_qrom_128_end_to_end_soundness`, `prod_hop4_m23_zk_qrom_128_end_to_end_soundness`,
       & `hop4_bridge_zk_qrom_implies_verifyTransparentMulti` / `prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti`
       (`verifyBoundHop4ZkForWhirVerWith` → `WhirForgeZkWithWeightGen` [directly bounded
       `≤ ((Q + Nv) / 2^128)^2 < 1` by `qrom_soundness_whir_gen_zk_with_weight_128`]
       ∨ `BadWhirVerAirZkTranscript` ∨ `DagSatisfied ∧ runWhirVerFsm = some true`, with
       `¬ WhirVerDagPushOk` completely discharged by `checkDagPushSafe`!).
  3. Strict axiom audit fences (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.CoreChipExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.WhirVerExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCerts

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.WhirVerTables
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
open scoped BigOperators

/-! ## 1. Concrete Numerical Soundness Error Bounds over `ℝ` (`|Fp^5| > (2^63)^5 = 2^315`) -/

set_option maxRecDepth 2000 in
/-- Exact field-size lower bound `|Fp^5| = (2^64 - 2^32 + 1)^5 > (2^63)^5 = 2^315`. -/
theorem goldilocks_order_pow_five_gt : ((2 : ℝ) ^ 63) ^ 5 < (Goldilocks.order : ℝ) ^ 5 := by
  have h1 : (2 : ℕ) ^ 63 < Goldilocks.order := by unfold Goldilocks.order; decide
  have h1R : (2 : ℝ) ^ 63 < (Goldilocks.order : ℝ) := by exact_mod_cast h1
  exact pow_lt_pow_left₀ h1R (pow_nonneg (by norm_num) 63) (by decide)

/-- Exact `FractionLE` bound (`≤ (2 * records.size + 4) / p^5`) for `BadZkMaskEta`. -/
theorem badZkMaskEta_fractionLE (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5) :
    FractionLE (fun eta : Fp5Model =>
      let discs := hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh
      (∃ d ∈ discs, d ≠ 0) ∧ (residualsPoly discs).eval eta = 0)
      (((2 * records.size + 4 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  let discs := hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
    lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh
  have hlen : discs.length = 2 * records.size + 4 := by
    dsimp only [discs]
    unfold hop4ZkMaskDiscrepancies
    simp [List.length_append, List.length_flatMap, List.sum_replicate]
    omega
  by_cases hex : ∃ d ∈ discs, d ≠ 0
  · have hsz := foldResiduals_schwartz_zippel hex
    rw [hlen] at hsz
    exact hsz.mono_left fun _ h => h.2
  · refine ⟨∅, by positivity, fun _ h => False.elim (hex h.1)⟩

/-- Upper bound on the number of GKR layers in `gkrLayerSchedule l`: at most `l` layers
(in fact `⌈l / 2⌉` layers since every layer except possibly the top binary layer has arity `2`). -/
theorem gkrLayerSchedule_size_le (l : ℕ) : (gkrLayerSchedule l).size ≤ l := by
  have hval := gkrLayerSchedule_valid l
  have hgo : ∀ (d : ℕ) (ls : List GkrLayerSpec),
      GkrSpecsValid d ls → ls.length + d ≤ d + (ls.map fun s => s.arity).sum := by
    intro d ls
    induction ls generalizing d with
    | nil => intro _; simp
    | cons spec rest ih =>
      rintro ⟨hbd, har, hrest⟩
      have h1 := ih (d + spec.arity) hrest
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have har1 : 1 ≤ spec.arity := by rcases har with h | h <;> omega
      omega
  have hlen := hgo 0 (gkrLayerSchedule l).toList hval.1
  have hsum : ((gkrLayerSchedule l).toList.map fun s => s.arity).sum = l := by
    have h2 := hval.2
    unfold gkrSpecsAritySum at h2
    exact h2
  rw [hsum, zero_add, add_zero, Array.length_toList] at hlen
  exact hlen

/-- Total transparent shift-batching error (`m`-round degree-2 sumcheck + `120`-slot peeling):
`≤ (2 * m + 26) / p^5` (backed by `shiftBatch_trans_rbr_bound` + `badShift*_fractionLE`). -/
noncomputable def shiftBatchTransError (m : ℕ) : ℝ :=
  ((2 * m + 26 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- Total ZK shift-batching + ZOOK mask-batching error (`BadZkMaskEta` + `(m+1)`-round degree-2
sumcheck + `120`-slot peeling): `≤ (2 * (m + 1) + 26 + 2 * (gkrLayerSchedule (m + 2)).size + 4) / p^5`
(backed by `badZkMaskEta_fractionLE` + `shiftBatch_zk_rbr_bound` + `badShift*_fractionLE`). -/
noncomputable def shiftBatchZkError (m : ℕ) : ℝ :=
  ((2 * (m + 1) + 26 + 2 * (gkrLayerSchedule (m + 2)).size + 4 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- Total transparent outer degree-5 AIR sumcheck + peeling error:
`≤ (6 * (m - 2) + resCount + 2) / p^5`
(backed by `outer_air_trans_rbr_bound` + `badOuter{TauHi,Zeta,LamNum,LamDen}_bound`). -/
noncomputable def outerAirTransError (m resCount : ℕ) : ℝ :=
  ((6 * (m - 2) + resCount + 2 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- Total ZK outer degree-5 AIR sumcheck + peeling error:
`≤ (5 * (m - 1) + (m - 2) + resCount + 2) / p^5`
(backed by `outer_air_zk_rbr_bound` + `badOuter{TauHi,Zeta,LamNum,LamDen}_bound`). -/
noncomputable def outerAirZkError (m resCount : ℕ) : ℝ :=
  ((5 * (m - 1) + (m - 2) + resCount + 2 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- Total multi-layer 4-ary / top-binary GKR chain error (Transparent & ZK):
at most `m + 2` layers, each with `≤ m + 2` degree-`≤ 5` sumcheck rounds + `lam` (`1/p^5`)
+ child-fold (`≤ 4/p^5`), giving `≤ (5 * (m + 2) + 5) * (m + 2) / p^5`
(backed by `gkr{2,4}{Trans,Zk}_rbr_bound` + `badGkrLam_bound` + `badGkrFold{2,4}_bound`). -/
noncomputable def gkrChainError (m : ℕ) : ℝ :=
  (((5 * (m + 2) + 5) * (m + 2) : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- Total LogUp rational bus-fingerprint collision error (`alphaLu` + `betaBus`):
`≤ 2 * (35 * 2^(m - 2) + 32) * (maxTupleLen + 1) / p^5`
(backed by `badLogUpAlpha_bound` + `badLogUpBeta_bound` + `{core,whirVer}TraceBusItems_bounds`). -/
noncomputable def logUpBusError (m maxTupleLen : ℕ) : ℝ :=
  ((2 * (35 * 2 ^ (m - 2) + 32) * (maxTupleLen + 1) : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- ZOOK `ExtraMaskOpening` random linear combination error bound (`22 / p^5`):
conservative union covering degree-20 `betaMask` RLC (`20` columns + `1` mask; note
`Hop4AirSound.extraMask_betaMask_schwartz_zippel` proves `1/p^5` for single linear separation)
plus `zookRho` (`1/p^5`, `Hop4AirSound.extraMask_zookRho_schwartz_zippel`). -/
noncomputable def extraMaskEvalError : ℝ :=
  (22 : ℝ) / (Goldilocks.order : ℝ) ^ 5

/-- Total non-WHIR interactive/Fiat-Shamir soundness error for `Hop 3` (`CoreChipAir` v2, Transparent). -/
noncomputable def hop3NonWhirError (m : ℕ) : ℝ :=
  shiftBatchTransError m + outerAirTransError m coreChipV2ResidualCount +
    gkrChainError m + logUpBusError m 12

/-- Total non-WHIR interactive/Fiat-Shamir soundness error for `Hop 4` / `Hop 4a` (`WhirVerAir`, Transparent). -/
noncomputable def hop4TransNonWhirError (m : ℕ) : ℝ :=
  shiftBatchTransError m + outerAirTransError m whirVerAirResidualCount +
    gkrChainError m + logUpBusError m 17

/-- Total non-WHIR interactive/Fiat-Shamir soundness error for `Hop 4` / `Hop 4b` (`WhirVerAir`, Hiding ZK). -/
noncomputable def hop4ZkNonWhirError (m : ℕ) : ℝ :=
  shiftBatchZkError m + outerAirZkError m whirVerAirResidualCount +
    gkrChainError m + logUpBusError m 17 + extraMaskEvalError

set_option maxRecDepth 2000 in
private theorem div_gl5_lt_two_neg_256 {num : ℕ} (hnum : num < 2 ^ 59) :
    (num : ℝ) / (Goldilocks.order : ℝ) ^ 5 < 1 / ((2 : ℝ) ^ 128) ^ 2 := by
  have hp5 : ((2 : ℝ) ^ 63) ^ 5 < (Goldilocks.order : ℝ) ^ 5 := goldilocks_order_pow_five_gt
  have h2Pos : (0 : ℝ) < 2 := by norm_num
  have hp5Pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 :=
    lt_trans (pow_pos (pow_pos h2Pos 63) 5) hp5
  have h256Pos : (0 : ℝ) < ((2 : ℝ) ^ 128) ^ 2 := pow_pos (pow_pos h2Pos 128) 2
  rw [div_lt_div_iff₀ hp5Pos h256Pos, one_mul]
  have hnumR : (num : ℝ) < (2 : ℝ) ^ 59 := by exact_mod_cast hnum
  have h128 : (2 : ℝ) ^ 128 = (2 : ℝ) ^ 63 * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 2 := by
    rw [← pow_add, ← pow_add]
  have h63 : (2 : ℝ) ^ 59 * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ 2) = (2 : ℝ) ^ 63 := by
    rw [← pow_add, ← pow_add]
  have hpowEq : (2 : ℝ) ^ 59 * ((2 : ℝ) ^ 128) ^ 2 = ((2 : ℝ) ^ 63) ^ 5 := by
    rw [h128]
    calc (2 : ℝ) ^ 59 * ((2 : ℝ) ^ 63 * (2 : ℝ) ^ 63 * (2 : ℝ) ^ 2) ^ 2
        = ((2 : ℝ) ^ 63) ^ 4 * ((2 : ℝ) ^ 59 * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ 2)) := by ring
      _ = ((2 : ℝ) ^ 63) ^ 4 * (2 : ℝ) ^ 63 := by rw [h63]
      _ = ((2 : ℝ) ^ 63) ^ 5 := by ring
  calc (num : ℝ) * ((2 : ℝ) ^ 128) ^ 2
      < (2 : ℝ) ^ 59 * ((2 : ℝ) ^ 128) ^ 2 := mul_lt_mul_of_pos_right hnumR h256Pos
    _ = ((2 : ℝ) ^ 63) ^ 5 := hpowEq
    _ < (Goldilocks.order : ℝ) ^ 5 := hp5

set_option maxRecDepth 2000 in
/-- **Concrete Numerical Soundness Bound (`Hop 3` `CoreChipAir` v2):**
For ALL `5 ≤ m ≤ 27`, total non-WHIR AIR/GKR/LogUp/Shift error is `< 2^-256 = (2^-128)^2`
(`≪ 2^-200`, and `128+` bits below WHIR's `2^-128` QROM floor!). -/
theorem hop3NonWhirError_lt_two_neg_256 {m : ℕ} (hm5 : 5 ≤ m) (hm27 : m ≤ 27) :
    hop3NonWhirError m < 1 / ((2 : ℝ) ^ 128) ^ 2 := by
  unfold hop3NonWhirError shiftBatchTransError outerAirTransError gkrChainError logUpBusError
  rw [← add_div, ← add_div, ← add_div]
  have hcast : ((2 * m + 26 : ℕ) : ℝ) + ((6 * (m - 2) + coreChipV2ResidualCount + 2 : ℕ) : ℝ) +
      (((5 * (m + 2) + 5) * (m + 2) : ℕ) : ℝ) + ((2 * (35 * 2 ^ (m - 2) + 32) * (12 + 1) : ℕ) : ℝ) =
      (((2 * m + 26) + (6 * (m - 2) + coreChipV2ResidualCount + 2) +
        (5 * (m + 2) + 5) * (m + 2) + 2 * (35 * 2 ^ (m - 2) + 32) * 13 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  apply div_gl5_lt_two_neg_256
  have hres := coreChipV2ResidualCount_le
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : (5 * (m + 2) + 5) * (m + 2) ≤ (5 * 29 + 5) * 29 := Nat.mul_le_mul (by omega) (by omega)
  omega

set_option maxRecDepth 2000 in
/-- **Concrete Numerical Soundness Bound (`Hop 4` / `Hop 4a` `WhirVerAir`, Transparent):**
For ALL `5 ≤ m ≤ 27`, total non-WHIR AIR/GKR/LogUp/Shift error is `< 2^-256 = (2^-128)^2` (`≪ 2^-200`). -/
theorem hop4TransNonWhirError_lt_two_neg_256 {m : ℕ} (hm5 : 5 ≤ m) (hm27 : m ≤ 27) :
    hop4TransNonWhirError m < 1 / ((2 : ℝ) ^ 128) ^ 2 := by
  unfold hop4TransNonWhirError shiftBatchTransError outerAirTransError gkrChainError logUpBusError
  rw [← add_div, ← add_div, ← add_div]
  have hcast : ((2 * m + 26 : ℕ) : ℝ) + ((6 * (m - 2) + whirVerAirResidualCount + 2 : ℕ) : ℝ) +
      (((5 * (m + 2) + 5) * (m + 2) : ℕ) : ℝ) + ((2 * (35 * 2 ^ (m - 2) + 32) * (17 + 1) : ℕ) : ℝ) =
      (((2 * m + 26) + (6 * (m - 2) + whirVerAirResidualCount + 2) +
        (5 * (m + 2) + 5) * (m + 2) + 2 * (35 * 2 ^ (m - 2) + 32) * 18 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  apply div_gl5_lt_two_neg_256
  have hres := whirVerAirResidualCount_le
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : (5 * (m + 2) + 5) * (m + 2) ≤ (5 * 29 + 5) * 29 := Nat.mul_le_mul (by omega) (by omega)
  omega

set_option maxRecDepth 2000 in
/-- **Concrete Numerical Soundness Bound (`Hop 4` / `Hop 4b` `WhirVerAir`, Hiding ZK):**
For ALL `5 ≤ m ≤ 27`, total non-WHIR ZK AIR/GKR/LogUp/Shift/Mask error is `< 2^-256 = (2^-128)^2` (`≪ 2^-200`). -/
theorem hop4ZkNonWhirError_lt_two_neg_256 {m : ℕ} (hm5 : 5 ≤ m) (hm27 : m ≤ 27) :
    hop4ZkNonWhirError m < 1 / ((2 : ℝ) ^ 128) ^ 2 := by
  unfold hop4ZkNonWhirError shiftBatchZkError outerAirZkError gkrChainError logUpBusError extraMaskEvalError
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  have hcast : ((2 * (m + 1) + 26 + 2 * (gkrLayerSchedule (m + 2)).size + 4 : ℕ) : ℝ) +
      ((5 * (m - 1) + (m - 2) + whirVerAirResidualCount + 2 : ℕ) : ℝ) +
      (((5 * (m + 2) + 5) * (m + 2) : ℕ) : ℝ) +
      ((2 * (35 * 2 ^ (m - 2) + 32) * (17 + 1) : ℕ) : ℝ) + (22 : ℝ) =
      (((2 * (m + 1) + 26 + 2 * (gkrLayerSchedule (m + 2)).size + 4) +
        (5 * (m - 1) + (m - 2) + whirVerAirResidualCount + 2) +
        (5 * (m + 2) + 5) * (m + 2) + 2 * (35 * 2 ^ (m - 2) + 32) * 18 + 22 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  apply div_gl5_lt_two_neg_256
  have hres := whirVerAirResidualCount_le
  have hsch := gkrLayerSchedule_size_le (m + 2)
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : (5 * (m + 2) + 5) * (m + 2) ≤ (5 * 29 + 5) * 29 := Nat.mul_le_mul (by omega) (by omega)
  omega

set_option maxRecDepth 4000 in
/-- Combined `≪ 2^-200` corollary across ALL three Boundary 1 prover configurations (`5 ≤ m ≤ 27`). -/
theorem nonWhirAirSoundnessError_lt_two_neg_200 {m : ℕ} (hm5 : 5 ≤ m) (hm27 : m ≤ 27) :
    hop3NonWhirError m < 1 / (2 : ℝ) ^ 200 ∧
    hop4TransNonWhirError m < 1 / (2 : ℝ) ^ 200 ∧
    hop4ZkNonWhirError m < 1 / (2 : ℝ) ^ 200 := by
  have h2Pos : (0 : ℝ) < 2 := by norm_num
  have hle : (1 : ℝ) / ((2 : ℝ) ^ 128) ^ 2 < 1 / (2 : ℝ) ^ 200 := by
    rw [div_lt_div_iff₀ (pow_pos (pow_pos h2Pos 128) 2) (pow_pos h2Pos 200),
        one_mul, one_mul]
    calc (2 : ℝ) ^ 200 = ((2 : ℝ) ^ 100) ^ 2 := by rw [← pow_mul]
      _ < ((2 : ℝ) ^ 128) ^ 2 :=
        pow_lt_pow_left₀ (pow_lt_pow_right₀ (by norm_num) (by decide))
          (pow_nonneg h2Pos.le 100) (by decide)
  exact ⟨lt_trans (hop3NonWhirError_lt_two_neg_256 hm5 hm27) hle,
         lt_trans (hop4TransNonWhirError_lt_two_neg_256 hm5 hm27) hle,
         lt_trans (hop4ZkNonWhirError_lt_two_neg_256 hm5 hm27) hle⟩

/-! ## 2. End-to-End Boundary 1 + PQ QROM-Q1 Composition Theorems -/

/-- Exact wire equivalence: `extractWhirRoot0 whirBody = some root0` implies `proofRoot0 whirBody = some root0`! -/
theorem extractWhirRoot0_implies_proofRoot0 {whirBody : ByteArray} {root0 : Digest64}
    (h : extractWhirRoot0 whirBody = some root0) :
    proofRoot0 whirBody = some root0 := by
  unfold extractWhirRoot0 at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, cur0⟩, hinit, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, r0⟩, hread, hret⟩
  have hr : r0 = root0 := Option.some.inj hret
  subst hr
  have hcur : cur0 = TwoCursor.mk whirBody 4 whirBody.size := by
    unfold TwoCursor.init at hinit
    split_ifs at hinit <;> cases hinit <;> rfl
  subst hcur
  unfold proofRoot0
  rw [hread]; rfl

/-- Public wrapper for `WhirQromGenCtx.OK` degree bound `d ≤ thrLo` at Round 0. -/
theorem whirQromGenCtx_d0_le_thrLo {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    (ctx.rcAt 0).cert.d ≤ (ctx.rcAt 0).cert.thrLo := by
  have h1 := hctx.step0Ok259.1.1.D_lt
  have h3 : 1 ≤ 2 ^ (ctx.rcAt 0).cert.κ := Nat.one_le_two_pow
  unfold WhirMCA.WhirCert.D at h1
  unfold WhirMCA.WhirCert.d
  omega

/-- **End-to-End `Hop 3` QROM + Boundary 1 Soundness Theorem (`hop3_qrom_end_to_end_soundness`):**
For ANY valid generalized QROM context `ctx : WhirQromGenCtx` (`2 ≤ R ≤ 6`, covering ALL locked
`R ∈ {4, 5, 6}` `Hop 3` presets, `ctx.p.logNumRows ≤ 27`), ANY oracle database `D`, ANY well-formed
guest Micro-VM program `prog` matching `(cfg.romLen, cfg.progRomDigest64)`, and guest refinement
`hProgSound`, acceptance of `verifyBoundHop3TransparentForProgWith (whirOracleOfDbFor ctx.numRounds D)`
unconditionally implies ONE of:
1. **WHIR PQ QROM Forgery (`WhirForgeTransparentGen`):** bounded `≤ ((Q + Nv) / 2^128)^2` against
   ALL `Q`-query quantum adversaries by `WhirQrom.qrom_soundness_whir_gen_transparent_128`,
2. **Non-WHIR AIR/GKR/LogUp/Shift/ROM Bad Event (`BadCoreAirTransTranscript`):**
   - the algebraic `Fp^5` disjuncts (`BadShiftBatchTrans`, `BadOuterAirTrans`, `BadGkrTransChain`,
     `BadLogUpAlpha`, `BadLogUpBeta`) sum to `≤ hop3NonWhirError ctx.p.logNumRows < 2^-256 ≪ 2^-200`,
   - while `BadCoreRomHash` is the separate computational BLAKE2b-512 compression collision event
     (explicitly quantified, excluded from the algebraic `hop3NonWhirError` sum), OR
3. **Unconditional `BatchVerifierV7` Acceptance (Option 1A `DOM_V7_VK_AUTH`: `v7VkAuthDigest64`,
   `Admissible.fixedActiveOk`, `verifyBatchV7Core = true`, & `verifyBatchPinned = true`)!** -/
theorem hop3_qrom_end_to_end_soundness
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64} {env : ByteArray}
    (prog : Array VmInstr)
    (hProgOk : coreProgOk prog) (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hAccept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim env = true)
    (hProgSound : ∀ tape maxSteps,
      runMicroVm prog (hop3PubIoMap innerVk claim) cfg.memSize maxSteps tape = some true →
      isPinnedAggregationVk innerVk = true ∧
      ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
        (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
          v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
        v7VkAuthDigest64 sys vkMeta = innerVk ∧
        verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalCoreBankedAirResidual evalCore16LogupLeaves ctx.p
        (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadCoreAirTransTranscript prog W wit den0 chain) ∨
    (isPinnedAggregationVk innerVk = true ∧
      ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
        (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
          v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
        v7VkAuthDigest64 sys vkMeta = innerVk ∧
        meetsCdhz25FloorHop3 0 sys.fri = true ∧
        1 ≤ pb.batch.preamble.headers.size ∧
        pb.batch.preamble.headers.size ≤ hop3MaxShards ∧
        Admissible.fixedActiveOk sys pb.batch.preamble = true ∧
        v7ClaimDigest64 (v7BatchClaims pb) = claim ∧
        v7PowWitnessesCanonical sys.fri pb = true ∧
        verifyBatchPinned (decide (1 < sys.fri.maxLogArity))
          v7InputMmcs v7FriMmcs v7BatchChallenger
          (v7BatchInit (v7BatchSeedBytes 0 sys.fri) (v7VkDigest64 sys vkMeta)) sys pb = true ∧
        verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true) := by
  obtain ⟨_, _, _, _, _, whirBody, outer, hUnp, hAir, hRoot, hWhir⟩ :=
    verifyBoundHop3TransparentForProgWith_binds_root0_and_whir
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim env hAccept
  by_cases hOp : ExistsValidWhirOpeningTransparent D ctx.p (ctx.rcAt 0) outer.zWhir outer.targets outer.root0
  · have hOpenFn : ∀ (airS whirB : ByteArray) (out : OuterAirTransparentResult),
        unpackAirEnvelope env .transparent = some (airS, whirB) →
        verifyAirSectionTransparentWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
          (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) airS = some out →
        extractWhirRoot0 whirB = some out.root0 →
        Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
          out.zWhir out.targets whirB = true →
        ExistsValidWhirOpeningTransparent D ctx.p (ctx.rcAt 0) out.zWhir out.targets out.root0 := by
      intro airS whirB out hu ha _ _
      rcases Prod.mk.inj (Option.some.inj (hu.symm.trans hUnp)) with ⟨rfl, rfl⟩
      have ho : out = outer := Option.some.inj (ha.symm.trans hAir)
      subst ho; exact hOp
    obtain ⟨out', W, wit, den0, chain, hExt⟩ :=
      extract_coreChipAirV2Trace_of_verifyBoundHop3 prog hmLe (whirQromGenCtx_d0_le_thrLo hctx)
        hProgOk hCfgLen hCfgDig hAccept hOpenFn
    rcases hExt with hBad | hT
    · exact Or.inr (Or.inl ⟨out', W, wit, den0, chain, hBad⟩)
    · exact hT.elim fun T => Or.inr (Or.inr (chron_hop3_air_implies_batch_v7_accept T hProgSound))
  · left
    refine ⟨whirBody, outer, outer.root0, extractWhirRoot0_implies_proofRoot0 hRoot, ?_, hOp⟩
    exact hWhir

/-- Every production `prodWhirVerConfigFor` satisfies `phaseTableWellFormed` (discharged via
kernel-checked `prodWhirVerConfigFor_checkPhaseTableWellFormed` + `checkPhaseTableWellFormed_sound`). -/
theorem prodWhirVerConfigFor_phaseTableWellFormed
    (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset) :
    phaseTableWellFormed (prodWhirVerConfigFor viaM24Bridge tier preset).phaseTable :=
  checkPhaseTableWellFormed_sound (prodWhirVerConfigFor_checkPhaseTableWellFormed viaM24Bridge tier preset)

/-- **End-to-End Transparent `Hop 4` / `Hop 4a` QROM + Boundary 1 Soundness Theorem:**
Works uniformly for BOTH direct (`hop4aVk? = none`) AND bridged (`hop4aVk? = some h4a`) `Hop 4`/`4a`
across ALL valid generalized QROM contexts `ctx : WhirQromGenCtx` (`2 ≤ R ≤ 6`, `ctx.p.logNumRows ≤ 27`),
with `¬ WhirVerDagPushOk` completely discharged by `checkDagPushSafe` + `DagOutputsOutside dag 16 349`! -/
theorem hop4_transparent_qrom_end_to_end_soundness
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry) {cert : DagPushCert}
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  obtain ⟨_, _, _, _, _, whirBody, outer, hUnp, hAir, hRoot, hWhir⟩ :=
    verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim hop3Vk env hop4aVk? hAccept
  by_cases hOp : ExistsValidWhirOpeningTransparent D ctx.p (ctx.rcAt 0) outer.zWhir outer.targets outer.root0
  · have hOpenFn : ∀ (airS whirB : ByteArray) (out : OuterAirTransparentResult),
        unpackAirEnvelope env .transparent = some (airS, whirB) →
        verifyWhirVerAirSectionTransparentWith (whirOracleOfDbFor ctx.numRounds D) cfg.phaseTable ctx.p
          (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
          (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airS = some out →
        extractWhirRoot0 whirB = some out.root0 →
        Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
          out.zWhir out.targets whirB = true →
        ExistsValidWhirOpeningTransparent D ctx.p (ctx.rcAt 0) out.zWhir out.targets out.root0 := by
      intro airS whirB out hu ha _ _
      rcases Prod.mk.inj (Option.some.inj (hu.symm.trans hUnp)) with ⟨rfl, rfl⟩
      have ho : out = outer := Option.some.inj (ha.symm.trans hAir)
      subst ho; exact hOp
    obtain ⟨out', W, wit, den0, chain, hExt⟩ :=
      extract_whirVerAirTrace_of_verifyBoundHop4Transparent dag cert hmLe (whirQromGenCtx_d0_le_thrLo hctx)
        hPhWf hSafe hSsa hDagOut hCfgLen hCfgDig hAccept hOpenFn
    rcases hExt with hBad | hT
    · exact Or.inr (Or.inl ⟨out', W, wit, den0, chain, hBad⟩)
    · exact Or.inr (Or.inr hT)
  · left
    refine ⟨whirBody, outer, outer.root0, extractWhirRoot0_implies_proofRoot0 hRoot, ?_, hOp⟩
    exact hWhir

/-- **Production-Specialized Transparent `Hop 4` / `Hop 4a` QROM + Boundary 1 Soundness Theorem:**
Discharges BOTH `phaseTableWellFormed` and `checkDagPushSafe` automatically across all 9
`prodWhirVerConfigFor` configurations (`¬ WhirVerDagPushOk` eliminated!). -/
theorem prod_hop4_transparent_qrom_end_to_end_soundness
    (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : (prodWhirVerConfigFor viaM24Bridge tier preset).dagLen = dag.size)
    (hCfgDig : (prodWhirVerConfigFor viaM24Bridge tier preset).innerDagDigest64 =
      dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor viaM24Bridge tier preset)
      ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    let cfg := prodWhirVerConfigFor viaM24Bridge tier preset
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  obtain ⟨cert, hSafe⟩ := prodWhirVerConfigFor_dagPushSafe viaM24Bridge tier preset
  exact hop4_transparent_qrom_end_to_end_soundness hctx hmLe dag
    (prodWhirVerConfigFor_phaseTableWellFormed viaM24Bridge tier preset)
    hSafe hSsa hDagOut hCfgLen hCfgDig hAccept

/-- **End-to-End Transparent `Hop 4` → `Hop 3` QROM Composition Corollary:**
Composes `hop4_transparent_qrom_end_to_end_soundness` directly with
`chron_hop4_air_implies_verifyBoundHop3Transparent`, with `¬ WhirVerDagPushOk` completely eliminated! -/
theorem hop4_transparent_qrom_implies_verifyBoundHop3Transparent
    {H3 : WhirHashOracle} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry) {cert : DagPushCert}
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim hop3Vk env none = true)
    (hScheduleSound : ∀ tape maxSteps,
      DagSatisfied dag tape.dagRegs →
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64With H3 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith H3 hop3Cfg hop3Params innerVk claim hop3Env = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (hop4PubIoBytesOpt innerVk claim hop3Vk none)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk none) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    (hop3VkDigest64With H3 hop3Params innerVk = hop3Vk ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith H3 hop3Cfg hop3Params innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith H3 hop3Params
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith H3 hop3Params outer.zWhir outer.targets whirBody = true) := by
  rcases hop4_transparent_qrom_end_to_end_soundness hctx hmLe dag hPhWf hSafe hSsa hDagOut hCfgLen hCfgDig hAccept with
    hF | hB | hT
  · exact Or.inl hF
  · exact Or.inr (Or.inl hB)
  · exact hT.elim fun T => Or.inr (Or.inr (chron_hop4_air_implies_verifyBoundHop3Transparent T hScheduleSound))

/-- **Production-Specialized Transparent `Hop 4` → `Hop 3` QROM Composition Corollary:**
Automatically discharges `phaseTableWellFormed` and `checkDagPushSafe` for direct `prodWhirVerConfigFor`. -/
theorem prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent
    (tier : Hop3Tier) (preset : Hop4Preset)
    {H3 : WhirHashOracle} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : (prodWhirVerConfigFor false tier preset).dagLen = dag.size)
    (hCfgDig : (prodWhirVerConfigFor false tier preset).innerDagDigest64 =
      dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4TransparentForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor false tier preset)
      ctx.p innerVk claim hop3Vk env none = true)
    (hScheduleSound : ∀ tape maxSteps,
      DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      hop3VkDigest64With H3 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith H3 hop3Cfg hop3Params innerVk claim hop3Env = true) :
    let cfg := prodWhirVerConfigFor false tier preset
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (hop4PubIoBytesOpt innerVk claim hop3Vk none)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk none) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    (hop3VkDigest64With H3 hop3Params innerVk = hop3Vk ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith H3 hop3Cfg hop3Params innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith H3 hop3Params
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith H3 hop3Params outer.zWhir outer.targets whirBody = true) := by
  obtain ⟨cert, hSafe⟩ := prodWhirVerConfigFor_dagPushSafe false tier preset
  exact hop4_transparent_qrom_implies_verifyBoundHop3Transparent hctx hmLe dag
    (prodWhirVerConfigFor_phaseTableWellFormed false tier preset)
    hSafe hSsa hDagOut hCfgLen hCfgDig hAccept hScheduleSound

/-- Exact definitional identity (`rfl`) between `BaseFieldExtract.ExistsValidWhirZkWithWeightOpening`
and `WhirQrom.ExistsValidWhirOpeningZkWithWeight`. -/
theorem existsValidWhirZkWithWeightOpening_eq :
    ExistsValidWhirZkWithWeightOpening = ExistsValidWhirOpeningZkWithWeight := rfl

/-- **End-to-End Hiding ZK `Hop 4` / `Hop 4b` QROM + Boundary 1 Soundness Theorem:**
Explicitly and honestly decomposes hiding ZK `verifyBoundHop4ZkForWhirVerWith` acceptance into:
1. **Live `F9 05` ZK-with-Weight WHIR PQ QROM Forgery (`WhirForgeZkWithWeightGen`):**
   directly bounded `≤ ((Q + Nv) / 2^128)^2 < 1` against ALL `Q`-query quantum adversaries by
   `WhirQrom.qrom_soundness_whir_gen_zk_with_weight_128` (3-stage Round-0 peeling `β → γ → ρ`
   recovering all 6 clauses of `ExistsValidWhirOpeningZkWithWeight`, definitionally identical
   by `rfl` to `ExistsValidWhirZkWithWeightOpening`!),
2. **Non-WHIR ZK AIR/GKR/LogUp/Shift/Mask/DAG Bad Event (`BadWhirVerAirZkTranscript`):**
   - algebraic `Fp^5` disjuncts sum to `≤ hop4ZkNonWhirError ctx.p.logNumRows < 2^-256 ≪ 2^-200`,
   - while `BadWhirVerDagHash` is the separate computational BLAKE2b-512 compression collision event
     (explicitly quantified, excluded from `hop4ZkNonWhirError`), OR
3. **Concrete `ChronWhirVerAirTrace` (`DagSatisfied dag dagRegs` + accepting `runWhirVerFsm`)!**
(`¬ WhirVerDagPushOk` is completely discharged by `checkDagPushSafe` + `DagOutputsOutside dag 16 349`.) -/
theorem hop4_zk_qrom_end_to_end_soundness
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry) {cert : DagPushCert}
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (hSafe : checkDagPushSafe cfg.phaseTable cfg.memSize cert = true)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (Hop4ZkMaskLayout.build ctx.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
    Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  obtain ⟨_, layout, _, whirBody, outer, maskT, hLay, hUnp, hAir, hWhir⟩ :=
    verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim hop3Vk env hop4aVk? hAccept
  by_cases hOp : ExistsValidWhirZkWithWeightOpening D ctx.p (ctx.rcAt 0)
      outer.zWhir outer.targetsExt outer.extraMask outer.root0
  · have hOpenFn : ∀ (lay : Hop4ZkMaskLayout) (airS whirB : ByteArray)
        (out : OuterAirZkResult) (mT : GoldilocksExt5),
        validateHop4ZkLayout ctx.p = some lay →
        unpackAirEnvelope env .zk = some (airS, whirB) →
        verifyWhirVerAirSectionZkWith (whirOracleOfDbFor ctx.numRounds D) cfg.phaseTable ctx.p lay
          (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
          (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) airS = some out →
        verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
          out.zWhir out.targetsExt (some out.extraMask) whirB = some (out.root0, mT) →
        ExistsValidWhirZkWithWeightOpening D ctx.p (ctx.rcAt 0)
          out.zWhir out.targetsExt out.extraMask out.root0 := by
      intro lay airS whirB out _ hl hu ha _
      have hlEq : lay = layout := Option.some.inj (hl.symm.trans hLay)
      subst hlEq
      rcases Prod.mk.inj (Option.some.inj (hu.symm.trans hUnp)) with ⟨rfl, rfl⟩
      have ho : out = outer := Option.some.inj (ha.symm.trans hAir)
      subst ho; exact hOp
    obtain ⟨out', WExt, gMask, wit, y0, vDen0, chain, hExt⟩ :=
      extract_whirVerAirTrace_of_verifyBoundHop4Zk dag cert hmLe (whirQromGenCtx_d0_le_thrLo hctx)
        hPhWf hSafe hSsa hDagOut hCfgLen hCfgDig hAccept hOpenFn
    rcases hExt with hBad | hT
    · exact Or.inr (Or.inl ⟨out', WExt, gMask, wit, y0, vDen0, chain, hBad⟩)
    · exact Or.inr (Or.inr hT)
  · exact Or.inl ⟨whirBody, outer, outer.root0, maskT, hWhir, hOp⟩

/-- **Production-Specialized Hiding ZK `Hop 4` / `Hop 4b` QROM + Boundary 1 Soundness Theorem:**
Discharges BOTH `phaseTableWellFormed` and `checkDagPushSafe` automatically across all 9
`prodWhirVerConfigFor` configurations (`¬ WhirVerDagPushOk` eliminated, and outer WHIR forgery
directly expressed as `WhirForgeZkWithWeightGen`!). -/
theorem prod_hop4_zk_qrom_end_to_end_soundness
    (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry)
    (hSsa : DagEntriesSsa dag) (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : (prodWhirVerConfigFor viaM24Bridge tier preset).dagLen = dag.size)
    (hCfgDig : (prodWhirVerConfigFor viaM24Bridge tier preset).innerDagDigest64 =
      dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) (prodWhirVerConfigFor viaM24Bridge tier preset)
      ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    let cfg := prodWhirVerConfigFor viaM24Bridge tier preset
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (Hop4ZkMaskLayout.build ctx.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
        (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
    Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  obtain ⟨cert, hSafe⟩ := prodWhirVerConfigFor_dagPushSafe viaM24Bridge tier preset
  exact hop4_zk_qrom_end_to_end_soundness hctx hmLe dag
    (prodWhirVerConfigFor_phaseTableWellFormed viaM24Bridge tier preset)
    hSafe hSsa hDagOut hCfgLen hCfgDig hAccept

/-- **End-to-End 2-Hop Bridge QROM Composition (`Hop 4b ZK → Hop 4a Trans → Hop 3`):**
Composes `hop4_zk_qrom_end_to_end_soundness` with `chron_hop4_bridge_zk_implies_verifyTransparentMulti`,
with `¬ WhirVerDagPushOk` completely eliminated and live `F9 05` WHIR forgery wired directly to
`WhirForgeZkWithWeightGen`! -/
theorem hop4_bridge_zk_qrom_implies_verifyTransparentMulti
    {preset : Hop4Preset} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {ctx4b : WhirQromGenCtx} (hctx4b : ctx4b.OK) (hmLe : ctx4b.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg4b cfg4a : WhirVerConfig} {dag4b dag4a : Array DagEntry} {cert4b : DagPushCert}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hPhWf : phaseTableWellFormed cfg4b.phaseTable)
    (hSafe : checkDagPushSafe cfg4b.phaseTable cfg4b.memSize cert4b = true)
    (hSsa : DagEntriesSsa dag4b) (hDagOut : DagOutputsOutside dag4b 16 349)
    (hCfgLen : cfg4b.dagLen = dag4b.size)
    (hCfgDig : cfg4b.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag4b)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx4b.numRounds D) cfg4b ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true)
    (h4bSound : ∀ tape maxSteps,
      DagSatisfied dag4b tape.dagRegs →
      runWhirVerFsm cfg4b.phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      ∃ (hop4aEnv : ByteArray) (_ : ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg4a dag4a),
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true)
    (h4aSound : ∀ tape maxSteps,
      DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm cfg4a.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg4a.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx4b with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx4b.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4b.phaseTable) ctx4b.p
        (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk (some hop4aVk))
        (hop4WhirVerSignedPubEntriesOpt cfg4b innerVk claim hop3Vk (some hop4aVk)) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain) ∨
    (hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      (∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
      ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
        Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true) := by
  rcases hop4_zk_qrom_end_to_end_soundness hctx4b hmLe dag4b hPhWf hSafe hSsa hDagOut hCfgLen hCfgDig hAccept with
    hF | hB | hT4b
  · exact Or.inl hF
  · exact Or.inr (Or.inl hB)
  · exact hT4b.elim fun T4b => Or.inr (Or.inr (chron_hop4_bridge_zk_implies_verifyTransparentMulti T4b h4bSound h4aSound))

/-- **Production-Specialized 2-Hop Bridge QROM Composition (`Hop 4b ZK → Hop 4a Trans → Hop 3`):**
Automatically discharges `phaseTableWellFormed` and `checkDagPushSafe` for bridged `prodWhirVerConfigFor`,
with outer `F9 05` WHIR forgery wired directly to `WhirForgeZkWithWeightGen`! -/
theorem prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {ctx4b : WhirQromGenCtx} (hctx4b : ctx4b.OK) (hmLe : ctx4b.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg4a : WhirVerConfig} {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hSsa : DagEntriesSsa dag4b) (hDagOut : DagOutputsOutside dag4b 16 349)
    (hCfgLen : (prodWhirVerConfigFor true tier preset).dagLen = dag4b.size)
    (hCfgDig : (prodWhirVerConfigFor true tier preset).innerDagDigest64 =
      dagDigest64With blake2bWhirOracle dag4b)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx4b.numRounds D) (prodWhirVerConfigFor true tier preset)
      ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true)
    (h4bSound : ∀ tape maxSteps,
      DagSatisfied dag4b tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor true tier preset).phaseTable
        (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
        (prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      ∃ (hop4aEnv : ByteArray) (_ : ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg4a dag4a),
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true)
    (h4aSound : ∀ tape maxSteps,
      DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm cfg4a.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg4a.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    let cfg4b := prodWhirVerConfigFor true tier preset
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx4b with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor ctx4b.numRounds D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4b.phaseTable) ctx4b.p
        (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
        (hop4PubIoBytesOpt innerVk claim hop3Vk (some hop4aVk))
        (hop4WhirVerSignedPubEntriesOpt cfg4b innerVk claim hop3Vk (some hop4aVk)) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain) ∨
    (hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      (∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
      ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
        Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true) := by
  obtain ⟨cert, hSafe⟩ := prodWhirVerConfigFor_dagPushSafe true tier preset
  exact hop4_bridge_zk_qrom_implies_verifyTransparentMulti hctx4b hmLe
    (prodWhirVerConfigFor_phaseTableWellFormed true tier preset)
    hSafe hSsa hDagOut hCfgLen hCfgDig hAccept h4bSound h4aSound

set_option maxRecDepth 2000 in
/-- **Combined PQ QROM-Q1 (`≤ ((Q+Nv)/2^128)^2`) + Non-WHIR Algebraic Dominance (`< 2^-256 = (2^-128)^2`) Theorem:**
Directly pairs `WhirQrom.qrom_soundness_whir_gen_transparent_128` with our concrete non-WHIR
AIR/GKR/LogUp/Shift/Mask bounds, certifying that WHIR's `2^-128` PQ QROM-Q1 floor completely
dominates all Boundary 1 algebraic soundness errors for every `5 ≤ m ≤ 27`! -/
theorem whir_qrom_128_dominates_nonWhir_error {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    (hm5 : 5 ≤ ctx.p.logNumRows) (hm27 : ctx.p.logNumRows ≤ 27)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen ctx
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    hop3NonWhirError ctx.p.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    hop4TransNonWhirError ctx.p.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    hop4ZkNonWhirError ctx.p.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 :=
  ⟨(qrom_soundness_whir_gen_transparent_128 hctx hmode hAdvU hψ0 hNv hN proofOf).1,
   hop3NonWhirError_lt_two_neg_256 hm5 hm27,
   hop4TransNonWhirError_lt_two_neg_256 hm5 hm27,
   hop4ZkNonWhirError_lt_two_neg_256 hm5 hm27⟩

set_option maxRecDepth 2000 in
/-- **Combined `F9 05` ZK-with-Weight PQ QROM-Q1 (`≤ ((Q+Nv)/2^128)^2 < 1`) + Non-WHIR Algebraic
Dominance (`< 2^-256 = (2^-128)^2`) Theorem (Closes Red-Team A1):**
Directly pairs `WhirQrom.qrom_soundness_whir_gen_zk_with_weight_128` (for live
`verifyWhirZkWithWeightWith ... (some em)`) with `hop4ZkNonWhirError`, certifying that `F9 05`
WHIR's `2^-128` PQ QROM-Q1 floor completely dominates all Boundary 1 algebraic errors for every
`5 ≤ m ≤ 27`! -/
theorem whir_zk_with_weight_qrom_128_dominates_nonWhir_error {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (em : ExtraMaskOpening)
    (hm5 : 5 ≤ ctx.p.logNumRows) (hm27 : ctx.p.logNumRows ≤ 27)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen ctx em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    hop4ZkNonWhirError ctx.p.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 :=
  let hq := qrom_soundness_whir_gen_zk_with_weight_128 hctx hmode hStep0W em hAdvU hψ0 hNv hN proofOf
  ⟨hq.1, hq.2, hop4ZkNonWhirError_lt_two_neg_256 hm5 hm27⟩

set_option maxRecDepth 2000 in
/-- **Combined Production `F9 05` ZK QROM-128 + Boundary 1 End-to-End Soundness Theorem:**
Uniformly pairs `prod_hop4_zk_qrom_end_to_end_soundness` (zero `¬ WhirVerDagPushOk`, outer WHIR
forgery expressed directly as `WhirForgeZkWithWeightGen`) with `qrom_soundness_whir_gen_zk_with_weight_128`
(`≤ ((Q + Nv) / 2^128)^2 < 1`) and `hop4ZkNonWhirError < 2^-256` for ANY certified ZK context
(`m = 22` or Option A `m = 23`)! -/
theorem prod_hop4_zk_qrom_128_end_to_end_soundness
    (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (hm5 : 5 ≤ ctx.p.logNumRows) (hm27 : ctx.p.logNumRows ≤ 27)
    (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen ctx em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let cfg := prodWhirVerConfigFor viaM24Bridge tier preset
    hop4ZkNonWhirError ctx.p.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    ∀ (D : WhirQromX → Option WhirQromY)
      (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64)
      (env : ByteArray) (dag : Array DagEntry),
      DagEntriesSsa dag →
      DagOutputsOutside dag 16 349 →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor ctx.numRounds D) cfg
        ctx.p innerVk claim hop3Vk env hop4aVk? = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
        WhirForgeZkWithWeightGen
          { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
          outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (ctx.p.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor ctx.numRounds D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
          (Hop4ZkMaskLayout.build ctx.p.logNumRows)
          (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
          (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
      Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) :=
  let hq := qrom_soundness_whir_gen_zk_with_weight_128 hctx hmode hStep0W em hAdvU hψ0 hNv hN proofOf
  ⟨hop4ZkNonWhirError_lt_two_neg_256 hm5 hm27, hq.1, hq.2,
   fun _ _ _ _ _ _ dag hSsa hDagOut hLen hDig hAcc =>
    prod_hop4_zk_qrom_end_to_end_soundness viaM24Bridge tier preset hctx hm27 dag
      hSsa hDagOut hLen hDig hAcc⟩

/-- Production Option A (`m_4 = 23`) `Hop 4` ZK QROM context matching `hop4ProdParams preset .zk`
(`hop4V7JM23ZkParams` / `hop4Cdhz25M23ZkParams`). -/
def prodHop4M23ZkCtx (preset : Hop4Preset)
    (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨hop4ProdParams preset .zk,
   match preset with
   | .v7J => WhirMCA.hop4V7JM23ZkWhirLadder.rounds
   | .cdhz25 => WhirMCA.hop4Cdhz25M23ZkWhirLadder.rounds,
   evalPointArr, targetsArr⟩

private theorem te_whirQromGenCtx_ok_of_ladder {p : WhirParams} {lad : WhirMCA.WhirLadderCert}
    (hFull : lad.FullQrom259OK)
    (h1 : p.numCols = 20 ∧ p.foldingFactor = 3 ∧ p.oodSamples = 2 ∧
      2 ≤ p.numRounds ∧ p.numRounds ≤ 6 ∧ lad.rounds.length = p.numRounds ∧
      p.shapeValid = true)
    (e1 t1 : Array GoldilocksExt5)
    (h2 : let ctx := WhirQromGenCtx.mk p lad.rounds e1 t1
      2 ≤ ctx.fln ∧ ctx.fln ≤ 9 ∧ ctx.m0 = ctx.pAct.logNumRows ∧
      (∀ k < ctx.numRounds, ctx.pAct.queries[k]? = some (ctx.rcAt k).numQueries) ∧
      (∀ k < ctx.numRounds, 0 < (ctx.rcAt k).numQueries) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).numQueries + 60 ≤ 192) ∧
      (∀ k < ctx.numRounds, 0 < (ctx.rcAt k).qpow) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).qpow < 64) ∧
      (∀ k < ctx.numRounds, ctx.pAct.queryPowBits = (ctx.rcAt k).qpow) ∧
      (∀ k < ctx.numRounds, ctx.logDomAt k = ctx.logLeavesAt k + 3) ∧
      (∀ k < ctx.numRounds, ctx.logDomAt k ≤ 32) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).cert.n = 2 ^ ctx.logDomAt k) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).cert.d = 2 ^ ctx.mAt k) ∧
      (∀ k < ctx.numRounds, 3 ≤ (ctx.rcAt k).cert.κ) ∧
      (Finset.range ctx.numRounds).sum (fun k =>
        (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) ≤ 31000) :
    (WhirQromGenCtx.mk p lad.rounds e1 t1).OK := by
  let ctx := WhirQromGenCtx.mk p lad.rounds e1 t1
  have hmem : ∀ k < ctx.numRounds, ctx.rcAt k ∈ lad.rounds := fun k hk => by
    have hlt : k < lad.rounds.length := by rw [h1.2.2.2.2.2.1]; exact hk
    have heq : ctx.rcAt k = lad.rounds[k]'hlt := by
      unfold WhirQromGenCtx.rcAt; simp [ctx, List.getD_eq_getElem?_getD, hlt]
    rw [heq]; exact List.getElem_mem hlt
  have hstep0 : (ctx.rcAt 0).step0OK259 := by
    cases hl : lad.rounds with
    | nil => exact absurd hl hFull.2.1
    | cons rc0 rest =>
      have h0eq : ctx.rcAt 0 = rc0 := by unfold WhirQromGenCtx.rcAt; simp [ctx, hl]
      rw [h0eq]; exact hFull.2.2.1 rc0 rest hl
  exact {
    numCols20 := h1.1, foldK3 := h1.2.1, ood2 := h1.2.2.1,
    numRoundsGe2 := h1.2.2.2.1, numRoundsLe6 := h1.2.2.2.2.1,
    rcsLen := h1.2.2.2.2.2.1, shapeOk := h1.2.2.2.2.2.2,
    flnPos := h2.1, flnLe9 := h2.2.1, m0EqAct := h2.2.2.1,
    qEq := h2.2.2.2.1, qPos := h2.2.2.2.2.1, qBound := h2.2.2.2.2.2.1,
    qpowPos := h2.2.2.2.2.2.2.1, qpowLt := h2.2.2.2.2.2.2.2.1,
    qpowEq := h2.2.2.2.2.2.2.2.2.1, domEq := h2.2.2.2.2.2.2.2.2.2.1,
    domLe32 := h2.2.2.2.2.2.2.2.2.2.2.1, nEq := h2.2.2.2.2.2.2.2.2.2.2.2.1,
    dEq := h2.2.2.2.2.2.2.2.2.2.2.2.2.1, κGe3 := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    qTotalBound := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    step0Ok259 := hstep0,
    rcQromOk := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.1,
    sub1Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.1,
    sub2Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.1,
    sub3Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.2.1,
    oodShiftOk259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.2.2 }

private theorem te_whirQromGenCtx_ok_subst {p : WhirParams} {rcs : List WhirMCA.WhirRoundCert}
    {e1 t1 e2 t2 : Array GoldilocksExt5}
    (h : (WhirQromGenCtx.mk p rcs e1 t1).OK) :
    (WhirQromGenCtx.mk p rcs e2 t2).OK :=
  { numCols20 := h.numCols20, foldK3 := h.foldK3, ood2 := h.ood2,
    numRoundsGe2 := h.numRoundsGe2, numRoundsLe6 := h.numRoundsLe6,
    rcsLen := h.rcsLen, shapeOk := h.shapeOk, flnPos := h.flnPos, flnLe9 := h.flnLe9,
    m0EqAct := h.m0EqAct, qEq := h.qEq, qPos := h.qPos, qBound := h.qBound,
    qpowPos := h.qpowPos, qpowLt := h.qpowLt, qpowEq := h.qpowEq, domEq := h.domEq,
    domLe32 := h.domLe32, nEq := h.nEq, dEq := h.dEq, κGe3 := h.κGe3,
    qTotalBound := h.qTotalBound, step0Ok259 := h.step0Ok259, rcQromOk := h.rcQromOk,
    sub1Ok259 := h.sub1Ok259, sub2Ok259 := h.sub2Ok259, sub3Ok259 := h.sub3Ok259,
    oodShiftOk259 := h.oodShiftOk259 }

theorem prodHop4M23ZkCtx_ok (preset : Hop4Preset) (e t : Array GoldilocksExt5) :
    (prodHop4M23ZkCtx preset e t).OK := by
  cases preset with
  | v7J =>
    exact te_whirQromGenCtx_ok_subst <|
      te_whirQromGenCtx_ok_of_ladder WhirMCA.hop4V7JM23ZkWhirLadder_fullQrom259_ok
        (by decide +kernel) #[] #[] (by decide +kernel)
  | cdhz25 =>
    exact te_whirQromGenCtx_ok_subst <|
      te_whirQromGenCtx_ok_of_ladder WhirMCA.hop4Cdhz25M23ZkWhirLadder_fullQrom259_ok
        (by decide +kernel) #[] #[] (by decide +kernel)

theorem prodHop4M23ZkCtx_step0Weight259_ok (preset : Hop4Preset) (e t : Array GoldilocksExt5) :
    ((prodHop4M23ZkCtx preset e t).rcAt 0).step0WeightOK259 := by
  cases preset with
  | v7J => exact WhirMCA.hop4V7JM23ZkRound0_step0Weight259_ok
  | cdhz25 => exact WhirMCA.hop4Cdhz25M23ZkRound0_step0Weight259_ok

set_option maxRecDepth 2000 in
/-- **Production Option A (`m_4 = 23`) `F9 05` ZK QROM-128 + Boundary 1 End-to-End Capstone:**
Automatically discharges `ctx.OK`, `step0WeightOK259`, `phaseTableWellFormed`, `checkDagPushSafe`
(ZERO `¬ WhirVerDagPushOk`!), and `5 ≤ 23 ≤ 27` across ALL 6 shipped Option A `m_4 = 23` ZK
configurations `(viaM24Bridge, tier, preset)`! -/
theorem prod_hop4_m23_zk_qrom_128_end_to_end_soundness
    (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (prodHop4M23ZkCtx preset evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let ctx := prodHop4M23ZkCtx preset evalPointArr targetsArr
    let cfg := prodWhirVerConfigFor viaM24Bridge tier preset
    hop4ZkNonWhirError 23 < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
        ((Q + Nv : ℝ) / (2 : ℝ) ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) ∧
    ∀ (D : WhirQromX → Option WhirQromY)
      (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64)
      (env : ByteArray) (dag : Array DagEntry),
      DagEntriesSsa dag →
      DagOutputsOutside dag 16 349 →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg
        (hop4ProdParams preset .zk) innerVk claim hop3Vk env hop4aVk? = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
        WhirForgeZkWithWeightGen
          { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
          outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (ctx.p.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor 5 D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable)
          (hop4ProdParams preset .zk)
          (Hop4ZkMaskLayout.build ctx.p.logNumRows)
          (hop4PubIoBytesOpt innerVk claim hop3Vk hop4aVk?)
          (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
      Nonempty (ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg dag) := by
  have hctx := prodHop4M23ZkCtx_ok preset evalPointArr targetsArr
  have hStep0W := prodHop4M23ZkCtx_step0Weight259_ok preset evalPointArr targetsArr
  have hmode : (prodHop4M23ZkCtx preset evalPointArr targetsArr).p.mode = .zk := by
    cases preset <;> rfl
  have hm23 : (prodHop4M23ZkCtx preset evalPointArr targetsArr).p.logNumRows = 23 := by
    cases preset <;> rfl
  have hmain := prod_hop4_zk_qrom_128_end_to_end_soundness viaM24Bridge tier preset hctx hmode
    hStep0W (by omega : 5 ≤ (prodHop4M23ZkCtx preset evalPointArr targetsArr).p.logNumRows)
    (by omega : (prodHop4M23ZkCtx preset evalPointArr targetsArr).p.logNumRows ≤ 27)
    em hAdvU hψ0 hNv hN proofOf
  refine ⟨by simpa [hm23] using hmain.1, hmain.2.1, hmain.2.2.1, ?_⟩
  intro D innerVk claim hop3Vk hop4aVk? env dag hSsa hDagOut hLen hDig hAcc
  cases preset with
  | v7J => exact hmain.2.2.2 D innerVk claim hop3Vk hop4aVk? env dag hSsa hDagOut hLen hDig hAcc
  | cdhz25 => exact hmain.2.2.2 D innerVk claim hop3Vk hop4aVk? env dag hSsa hDagOut hLen hDig hAcc

/-! ## 3. Strict Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.nonWhirAirSoundnessError_lt_two_neg_200' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonWhirAirSoundnessError_lt_two_neg_200

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.hop3_qrom_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop3_qrom_end_to_end_soundness

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.hop4_transparent_qrom_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_transparent_qrom_end_to_end_soundness

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.hop4_transparent_qrom_implies_verifyBoundHop3Transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_transparent_qrom_implies_verifyBoundHop3Transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.hop4_zk_qrom_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_zk_qrom_end_to_end_soundness

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.hop4_bridge_zk_qrom_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_bridge_zk_qrom_implies_verifyTransparentMulti

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prodWhirVerConfigFor_phaseTableWellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodWhirVerConfigFor_phaseTableWellFormed

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prod_hop4_transparent_qrom_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hop4_transparent_qrom_end_to_end_soundness

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prod_hop4_zk_qrom_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hop4_zk_qrom_end_to_end_soundness

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whir_qrom_128_dominates_nonWhir_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whir_qrom_128_dominates_nonWhir_error

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.existsValidWhirZkWithWeightOpening_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsValidWhirZkWithWeightOpening_eq

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whir_zk_with_weight_qrom_128_dominates_nonWhir_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whir_zk_with_weight_qrom_128_dominates_nonWhir_error

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prod_hop4_zk_qrom_128_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hop4_zk_qrom_128_end_to_end_soundness

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.prod_hop4_m23_zk_qrom_128_end_to_end_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_hop4_m23_zk_qrom_128_end_to_end_soundness

end Cryptix.CertiWHIR.Exec.TraceExtract
