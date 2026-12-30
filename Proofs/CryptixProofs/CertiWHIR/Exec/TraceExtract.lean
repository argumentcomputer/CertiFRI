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
     - `hop4_zk_qrom_end_to_end_soundness` & `hop4_bridge_zk_qrom_implies_verifyTransparentMulti`
       (`verifyBoundHop4ZkForWhirVerWith` → `¬ ExistsValidWhirZkWithWeightOpening` ∨ `BadWhirVerAirZkTranscript`
       ∨ `DagSatisfied ∧ runWhirVerFsm = some true` → 2-hop `Hop 4b → Hop 4a → Hop 3` acceptance).
  3. Strict axiom audit fences (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.CoreChipExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.WhirVerExtract

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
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

/-- **End-to-End Transparent `Hop 4` / `Hop 4a` QROM + Boundary 1 Soundness Theorem:**
Works uniformly for BOTH direct (`hop4aVk? = none`) AND bridged (`hop4aVk? = some h4a`) `Hop 4`/`4a`
across ALL valid generalized QROM contexts `ctx : WhirQromGenCtx` (`2 ≤ R ≤ 6`, `ctx.p.logNumRows ≤ 27`)! -/
theorem hop4_transparent_qrom_end_to_end_soundness
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry)
    (hPhWf : phaseTableWellFormed cfg.phaseTable) (hSsa : DagEntriesSsa dag)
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
      BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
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
      extract_whirVerAirTrace_of_verifyBoundHop4Transparent dag hmLe (whirQromGenCtx_d0_le_thrLo hctx)
        hPhWf hSsa hCfgLen hCfgDig hAccept hOpenFn
    rcases hExt with hBad | hNotPush | hT
    · exact Or.inr (Or.inl ⟨out', W, wit, den0, chain, Or.inl hBad⟩)
    · exact Or.inr (Or.inl ⟨out', W, wit, den0, chain, Or.inr hNotPush⟩)
    · exact Or.inr (Or.inr hT)
  · left
    refine ⟨whirBody, outer, outer.root0, extractWhirRoot0_implies_proofRoot0 hRoot, ?_, hOp⟩
    exact hWhir

/-- **End-to-End Transparent `Hop 4` → `Hop 3` QROM Composition Corollary:**
Composes `hop4_transparent_qrom_end_to_end_soundness` directly with
`chron_hop4_air_implies_verifyBoundHop3Transparent`! -/
theorem hop4_transparent_qrom_implies_verifyBoundHop3Transparent
    {H3 : WhirHashOracle} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {env : ByteArray}
    (dag : Array DagEntry)
    (hPhWf : phaseTableWellFormed cfg.phaseTable) (hSsa : DagEntriesSsa dag)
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
      BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
    (hop3VkDigest64With H3 hop3Params innerVk = hop3Vk ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith H3 hop3Cfg hop3Params innerVk claim hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith H3 hop3Params
          (hop3PubIoBytes innerVk claim)
          (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith H3 hop3Params outer.zWhir outer.targets whirBody = true) := by
  rcases hop4_transparent_qrom_end_to_end_soundness hctx hmLe dag hPhWf hSsa hCfgLen hCfgDig hAccept with
    hF | hB | hT
  · exact Or.inl hF
  · exact Or.inr (Or.inl hB)
  · exact hT.elim fun T => Or.inr (Or.inr (chron_hop4_air_implies_verifyBoundHop3Transparent T hScheduleSound))

/-- **End-to-End Hiding ZK `Hop 4` / `Hop 4b` QROM + Boundary 1 Soundness Theorem:**
Explicitly and honestly decomposes hiding ZK `verifyBoundHop4ZkForWhirVerWith` acceptance into:
1. **ZK WHIR `ExtraMaskOpening` Forgery (`¬ ExistsValidWhirZkWithWeightOpening`):** paired with
   `WhirQrom.qrom_soundness_whir_gen_zk_128` (`≤ ((Q + Nv) / 2^128)^2`) for the base ZK opening
   plus conservative `extraMaskEvalError = 22 / p^5` (degree-20 `betaMask` RLC + `zookRho`),
2. **Non-WHIR ZK AIR/GKR/LogUp/Shift/Mask/DAG Bad Event (`BadWhirVerAirZkTranscript`):**
   - algebraic `Fp^5` disjuncts sum to `≤ hop4ZkNonWhirError ctx.p.logNumRows < 2^-256 ≪ 2^-200`,
   - while `BadWhirVerDagHash` is the separate computational BLAKE2b-512 compression collision event
     (explicitly quantified, excluded from `hop4ZkNonWhirError`), OR
3. **Concrete `ChronWhirVerAirTrace` (`DagSatisfied dag dagRegs` + accepting `runWhirVerFsm`)!** -/
theorem hop4_zk_qrom_end_to_end_soundness
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmLe : ctx.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    {env : ByteArray} (dag : Array DagEntry)
    (hPhWf : phaseTableWellFormed cfg.phaseTable) (hSsa : DagEntriesSsa dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hAccept : verifyBoundHop4ZkForWhirVerWith
      (whirOracleOfDbFor ctx.numRounds D) cfg ctx.p innerVk claim hop3Vk env hop4aVk? = true) :
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
      ¬ ExistsValidWhirZkWithWeightOpening D ctx.p (ctx.rcAt 0)
        outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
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
      BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain ∨
        ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag) ∨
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
      extract_whirVerAirTrace_of_verifyBoundHop4Zk dag hmLe (whirQromGenCtx_d0_le_thrLo hctx)
        hPhWf hSsa hCfgLen hCfgDig hAccept hOpenFn
    rcases hExt with hBad | hNotPush | hT
    · exact Or.inr (Or.inl ⟨out', WExt, gMask, wit, y0, vDen0, chain, Or.inl hBad⟩)
    · exact Or.inr (Or.inl ⟨out', WExt, gMask, wit, y0, vDen0, chain, Or.inr hNotPush⟩)
    · exact Or.inr (Or.inr hT)
  · exact Or.inl ⟨whirBody, outer, maskT, hWhir, hOp⟩

/-- **End-to-End 2-Hop Bridge QROM Composition (`Hop 4b ZK → Hop 4a Trans → Hop 3`):**
Composes `hop4_zk_qrom_end_to_end_soundness` with `chron_hop4_bridge_zk_implies_verifyTransparentMulti`! -/
theorem hop4_bridge_zk_qrom_implies_verifyTransparentMulti
    {preset : Hop4Preset} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {ctx4b : WhirQromGenCtx} (hctx4b : ctx4b.OK) (hmLe : ctx4b.p.logNumRows ≤ 27)
    {D : WhirQromX → Option WhirQromY}
    {cfg4b cfg4a : WhirVerConfig} {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64} {env4b : ByteArray}
    (hPhWf : phaseTableWellFormed cfg4b.phaseTable) (hSsa : DagEntriesSsa dag4b)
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
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx4b.numRounds D) ctx4b.p
        outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
      ¬ ExistsValidWhirZkWithWeightOpening D ctx4b.p (ctx4b.rcAt 0)
        outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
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
      BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain ∨
        ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag4b) ∨
    (hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      (∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
      ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
        Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true) := by
  rcases hop4_zk_qrom_end_to_end_soundness hctx4b hmLe dag4b hPhWf hSsa hCfgLen hCfgDig hAccept with
    hF | hB | hT4b
  · exact Or.inl hF
  · exact Or.inr (Or.inl hB)
  · exact hT4b.elim fun T4b => Or.inr (Or.inr (chron_hop4_bridge_zk_implies_verifyTransparentMulti T4b h4bSound h4aSound))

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
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whir_qrom_128_dominates_nonWhir_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whir_qrom_128_dominates_nonWhir_error

end Cryptix.CertiWHIR.Exec.TraceExtract
