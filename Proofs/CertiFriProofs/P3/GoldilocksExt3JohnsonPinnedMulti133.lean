import CertiFriProofs.P3.GoldilocksExt3JohnsonPinnedMulti

/-!
# Tight `(3 / 4) / 2 ^ 133` Multi-Arity Pinned Soundness over `GoldilocksExt3` (EP1)

Tightens the variable-arity pinned batch verifier soundness for Endpoint 1
(`FriParams.compact400KBBalanced`: `logBlowup = 4`, `logFinalPolyLen = 8`, `maxLogArity = 3`,
`numQueries = 58`, `commitPowBits = 0`, `queryPowBits = 28`) over `GoldilocksExt3`
(`|Fp3Model| = Goldilocks.order ^ 3`) from `(3 / 4) / 2 ^ 128` to `(3 / 4) / 2 ^ 133`,
providing the exact `133`-bit round-by-round soundness error required for 64-bit QROM-Q1
post-quantum security over 32-byte `Digest` (`|Digest| = 2 ^ 256`).

## Agreement & Bounds

* Agreement `θ = 289 / 1024`, blowup `B = 16`:
  * Exact Johnson list size `(289 / 1024 - 1 / 16) / ((289 / 1024) ^ 2 - 1 / 16) < 14`, so
    `L = 13` (`Nat.choose 13 2 = 78`).
  * Query error `(289 / 1024) ^ 58 / 2 ^ 28 ≤ (3 / 4) / 2 ^ 133`.
  * Tier-2 logarithmic-scaling batching/folding bounds hold for `Hmax = 27` (`sys.maxLogDegree ≤ 23`)
    and `Kmax = 14` (`kCol + kOpen ≤ 14`), with `Rmax = 8`, `Lmax = 45`, `LJ_ub = 10`.

## Contents

1. **Multi-arity PCS bound at `(3 / 4) / 2 ^ 133`:**
   * `rbrSound_pcsTensorMulti_compact400KBBalanced_289_133`
2. **Pinned multi-arity shard PCS & full state `RbrSound` at `(3 / 4) / 2 ^ 133`:**
   * `div_card_le_133`, `roundErrJ_le_133`, `roundErrP_le_133`, `roundErrP_ep1_le_133`
   * `rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133`
   * `rbrSound_sdoomedPinnedMulti_ep1_289_133`
3. **Classical ROM Multi-Arity Pinned Soundness at `(3 / 4) / 2 ^ 133`:**
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32`
-/

namespace CertiFri.P3.GoldilocksExt3

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.Oracle CertiFri.PcsRbr OracleComp CertiFri.P3.Exec

/-! ## 1. Multi-Arity PCS Bound at `(3 / 4) / 2 ^ 133` (`θ = 289 / 1024`, `Hmax = 27, Kmax = 14`) -/

section MultiPcs133

/-- Profile-driven Tier-2 `133`-bit Johnson `RbrSound` for multi-arity tensor FRI over
`Fp3Model` (`εmax = (3 / 4) / 2 ^ 133`). -/
private theorem rbrSound_pcsTensorMulti_johnson_log_of_profile_133
    (lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ)
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hKpos : 1 ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : (2 * q ^ 2 * p * 2 ^ lb + q ^ 3 + 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ 133 * Kmax *
      (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift (tensorCoordMulti params shape arities)
          ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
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
    rw [div_le_one (Nat.cast_pos.mpr hq_pos)]
    exact_mod_cast hpq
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
    set nc : ℕ := 2 ^ (H - c)
    set dc : ℕ := 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen
    set Ac : ℕ := ⌈((p : ℝ) / q) * (nc : ℝ)⌉₊
    have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
      unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
    have hnc_eq : nc = B * dc := by
      dsimp only [nc, dc, B]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hdc_pos : 1 ≤ dc := Nat.mul_pos (pow_pos two_pos _) (pow_pos two_pos _)
    have hnc_pos : 0 < nc := pow_pos two_pos _
    have hprod_pos : (0 : ℝ) < ((p : ℝ) / q) * (nc : ℝ) :=
      mul_pos hθ0 (Nat.cast_pos.mpr hnc_pos)
    have hAc_pos : 1 ≤ Ac := Nat.ceil_pos.mpr hprod_pos
    have hAc_le : Ac ≤ nc := by
      apply Nat.ceil_le.mpr
      calc ((p : ℝ) / q) * (nc : ℝ) ≤ 1 * (nc : ℝ) :=
            mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
        _ = (nc : ℝ) := one_mul _
    have hAc_lo : p * nc ≤ q * Ac := by
      have h1 : ((p : ℝ) / q) * (nc : ℝ) ≤ (Ac : ℝ) := Nat.le_ceil _
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (p : ℝ) * (nc : ℝ) ≤ (q : ℝ) * (Ac : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hq_r.le
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hAc_hi : q * (Ac - 1) < p * nc := by
      have h1 : (Ac : ℝ) < ((p : ℝ) / q) * (nc : ℝ) + 1 := Nat.ceil_lt_add_one hprod_pos.le
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (q : ℝ) * ((Ac - 1 : ℕ) : ℝ) < (p : ℝ) * (nc : ℝ) := by
        rw [Nat.cast_sub hAc_pos, Nat.cast_one]
        have hsub : (Ac : ℝ) - 1 < ((p : ℝ) / q) * (nc : ℝ) := by linarith
        have := mul_lt_mul_of_pos_left hsub hq_r
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff nc dc Ac k hk2
    have hnat2 := curveListCoeff_le_of_ratio hdc_pos hB2 hnc_eq hq_pos hgap_nat
      hAc_lo hAc_hi hAc_le hAc_pos hR hL
    have hnc_cast : ((nc : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by dsimp only [nc]; push_cast; rfl
    rw [← hnc_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤ cT := by
    intro j _
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_le : B * (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen) ≤
        2 ^ H := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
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
  have hα_frac : (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) /
      ((Goldilocks.order : ℝ) ^ 3) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 133 * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        ((Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
          (2 : ℝ) ^ 133) =
        4 * (2 : ℝ) ^ 133 * (Kmax : ℝ) * ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) *
          (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hcoeff_nn : 0 ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
    mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
      hBpos.le) (by positivity)
  have hεα : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
      (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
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
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac
  have hεβ : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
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
        (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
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
      calc _ ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
            h1.trans h2
        _ = 1 * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
            rw [one_mul]
        _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_right hK1 hcoeff_nn
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    exact (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac)
  exact rbrSound_pcsTensorMulti_johnson_log params shape arities (hmax.trans hmax32) hpos
    hsum_eq hθ0 hθ1 hgap hcT0 hT_batch hT_fold hKM hεα hεβ hq

/-- Query-phase bound at `θ = 289 / 1024`, `58` queries, and `28`-bit query PoW:
`(289 / 1024) ^ 58 / 2 ^ 28 ≤ (3 / 4) / 2 ^ 133`. -/
private theorem johnson_289_1024_compact400KB_le_133 :
    ((289 : ℝ) / 1024) ^ FriParams.compact400KBBalanced.numQueries /
      2 ^ FriParams.compact400KBBalanced.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.compact400KBBalanced]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- **100% Unconditional `133`-Bit Johnson `RbrSound` for `FriParams.compact400KBBalanced`**
(`θ = 289 / 1024`, `logMaxHeight 4 shape ≤ 27`, `kCol + kOpen ≤ 14`) for ANY valid variable-arity
folding schedule `arities`, with round error literally `(3 / 4) / 2 ^ 133` and ZERO unproven
assumptions. -/
theorem rbrSound_pcsTensorMulti_compact400KBBalanced_289_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBBalanced.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBBalanced.logFinalHeight =
      logMaxHeight FriParams.compact400KBBalanced.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBBalanced.logBlowup shape) ≤ 14) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBBalanced shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBBalanced.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBBalanced shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBBalanced arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBBalanced shape arities)
          (289 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_133 4 289 1024 8 45 10 27 14
      FriParams.compact400KBBalanced shape arities rfl (by decide) hmax (by decide) hpos hsum_eq
      hk (by decide) johnson_289_1024_compact400KB_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

end MultiPcs133

/-! ## 2. Pinned Multi-Arity Shard PCS & Full State `RbrSound` at `(3 / 4) / 2 ^ 133` (`L = 13`) -/

section PinnedErr133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- A ratio `X / |Fp3Model|` is at most `(3 / 4) / 2 ^ 133` when
`4 * 2 ^ 133 * X ≤ 3 * Goldilocks.order ^ 3`. -/
theorem div_card_le_133 {X : ℕ}
    (h : 4 * 2 ^ 133 * X ≤ 3 * Goldilocks.order ^ 3) :
    (X : ℝ) / (Fintype.card Fp3Model : ℝ) ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  rw [hcard, div_le_div_iff₀ hP (by positivity)]
  have hr : ((4 * 2 ^ 133 * X : ℕ) : ℝ) ≤ ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hr
  linarith

omit [Inhabited D] [DecidableEq D] in
/-- Every Johnson-regime round error over `GoldilocksExt3` is at most `(3 / 4) / 2 ^ 133`,
provided `L * (constraintBound - 1)` and `L * zetaBound + cosetBound` fit under
`(3 / 4) * p ^ 3 / 2 ^ 133`. -/
theorem roundErrJ_le_133 (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 133 := by positivity
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h
    linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
/-- **The round errors of the pinned state function over `GoldilocksExt3` at `(3 / 4) / 2 ^ 133`.**
Every round error `roundErrP` is at most `(3 / 4) / 2 ^ 133`, provided the pinning round
(`C(L, 2) * rows` points), the two unique-decoding lookup rounds (`2 * rowItemBound` and
`2 * rowItemBound * lenBound` points), and the Johnson constraint and out-of-domain rounds fit
under `(3 / 4) * p ^ 3 / 2 ^ 133`. -/
theorem roundErrP_le_133 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (L.choose 2 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hJ0 : ∀ j < 2, roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 133) j = 0 := fun j hj => by
    unfold roundErrJ; exact ite_eq_left hj
  unfold roundErrP pinPrefixErr
  split_ifs with h0 h1 h2
  · subst h0
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_133 hpin
  · subst h1
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_133 hβ
  · subst h2
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_133 hγ
  · rw [zero_add]
    exact roundErrJ_le_133 sys L hC hZ (i - 1)

omit [Inhabited D] [DecidableEq D] in
/-- **Endpoint 1 (`L = 13`, `C(13, 2) = 78`) round errors of the pinned state function at
`(3 / 4) / 2 ^ 133`.** -/
theorem roundErrP_ep1_le_133 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B 13 ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 :=
  roundErrP_le_133 sys B 13 hC hZ hβ hγ (by rw [show Nat.choose 13 2 = 78 by decide]; exact hpin) i

end PinnedErr133

section PinnedMultiPcs133

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] in
/-- **The `133`-bit multi-arity tensor PCS bound at the pinned shape for
`FriParams.compact400KBBalanced` (`θ = 289 / 1024`)**, for every supported shard of a system with
`sys.maxLogDegree ≤ 23` (so `logMaxHeight ≤ 27`) and `kCol + kOpen ≤ 14` on supported pinned
shapes. -/
theorem rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (289 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 27 := by
    have hh := hs.height
    omega
  have hkv : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ 14 := by
    rw [hlb]; exact hk v hs
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBBalanced_289_133 _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hkv

/-- **Direct `133`-bit `RbrSound` of the full pinned multi-arity batch state function**
`sdoomedPinnedL ... (289 / 1024) ... (pinPcs true ...)` over `GoldilocksExt3` for Endpoint 1
(`FriParams.compact400KBBalanced`, `L = 13`), with uniform round error `(3 / 4) / 2 ^ 133`.
Plugs directly into `CertiFri.Qrom.v6_compressed_oracle_64bit_pq` for 64-bit QROM-Q1 soundness. -/
theorem rbrSound_sdoomedPinnedMulti_ep1_289_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (fun (i : ℕ)
          (t : Transcript (IMsg Goldilocks GoldilocksExt3 D Fp3Model)
            (UTensorChal Fp3Model fslots slots width) i) =>
        sdoomedPinnedL starkModel sys V (289 / 1024) B
          (pinPcs true starkModel sys (289 / 1024)) t.msgs (chalsOf t))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hstep : PinPcsStep
      (pinPcs (fslots := fslots) (slots := slots) (width := width) true starkModel sys (289 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
    pinPcsStep (multiArity := true) (by positivity) hfslots
      (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega)
      ⟨hcap, fun v hs =>
        rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk v hs⟩
  intro i _ t m hd
  have h := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V) (θ := 289 / 1024)
    (B := B) (L := 13) (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (by rw [hlb]; norm_num) hfslots hstep
    ((length_chalsOfT t).trans t.length_msgs.symm) m hd
  exact h.mono_right (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin t.msgs.length)

end PinnedMultiPcs133

/-! ## 3. Classical ROM Multi-Arity Pinned Soundness at `(3 / 4) / 2 ^ 133` -/

section PinnedMultiStark133

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
Endpoint 1 `FriParams.compact400KBBalanced` (`θ = 289 / 1024`, `L = 13`) over `GoldilocksExt3`**,
with tightened per-query error `(3 / 4) / 2 ^ 133`: the probability that
`verifyBatchTensorMultiArityPinned` (pruned paths, incremental sponge) accepts a batch within the
bounds for which no choice of one tuple per pair (shard, active circuit), each in its Johnson ball,
satisfying every constraint and taking at `z₀` the values the verifier absorbed, has balanced
lookup messages over the whole batch is at most
`N · (3 / 4) / 2 ^ 133 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133 (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (289 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (289 / 1024) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk v hs)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

/-- **The `133`-bit variable-arity pinned batch verifier at Endpoint 1
`FriParams.compact400KBBalanced` (`θ = 289 / 1024`, `L = 13`) with the 32-byte digest (`Digest`),
literal 128-bit bound**: `≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries` with
`6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (289 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans
    (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133 B s₀ sys hfri hdeg hk
      hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  refine (Budget128.mul_add_le_mul_add (Nat.cast_nonneg _) ?_).trans
    (Budget128.digest32_budget_nat hQ)
  norm_num

end PinnedMultiStark133

end CertiFri.P3.GoldilocksExt3
