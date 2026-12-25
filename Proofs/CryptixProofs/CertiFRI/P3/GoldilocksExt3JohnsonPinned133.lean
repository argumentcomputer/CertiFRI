import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinned
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyed

/-!
# Tightened 133-bit Pinned Binary Johnson Soundness over `GoldilocksExt3` (`θ = 553 / 1024`)

Tightens the binary-arity `v6` (`logBlowup = 2, numQueries ≥ 128, queryPowBits = 20`)
Johnson-regime soundness stack over `GoldilocksExt3` (`|Fp3Model| = Goldilocks.order ^ 3`) from
per-round error `(3 / 4) / 2 ^ 128` (`θ = 569 / 1024, L = 5`) to **`(3 / 4) / 2 ^ 133`**
(`θ = 553 / 1024, L = 7, C(7, 2) = 21`) for all shards with `logMaxHeight ≤ 25` (trace log-degree
`≤ 23`) and `kCol + kOpen ≤ 26`.

This unlocks both:
* **64-bit QROM-Q1** (`Cryptix.CertiFRI.Qrom.v6_qrom_q1_bound_cms19`) over 32-byte `Digest` (`|D| = 2 ^ 256`)
  via the uniform round-by-round soundness theorem `rbrSound_sdoomedPinned_v6_553_133`;
* **130.7-bit classical keyed byte-level soundness** (`verifyBytesPinned_soundness_v6_553_keyed_133`),
  raising the byte-level RBR term from `(5 M₀ + S · shardQ) / 2 ^ 128` to
  `(5 M₀ + S · shardQ) / 2 ^ 133`.

## Contents

1. **Generalized bit-target tensor PCS Johnson theorem**:
   * `johnson_553_1024_ge_128_pow20_le_three_quarters_133`:
     `(553 / 1024) ^ q / 2 ^ 20 ≤ (3 / 4) / 2 ^ 133` for all `q ≥ 128`.
   * `rbrSound_pcsTensor_johnson_log_of_profile_bits`: arbitrary bit-target `E : ℕ` profile lemma.
   * `rbrSound_pcsTensor_johnson_log_v6_553_133`: `RbrSound` at `θ = 553 / 1024`,
     `ε = (3 / 4) / 2 ^ 133`, `logMaxHeight ≤ 25`, `kCol + kOpen ≤ 26`.
2. **Pinned shape challenge helpers & 133-bit round error / shard PCS / full `RbrSound`**:
   * `maxWidth_starkShapePinned_le`, `maxOpeningsPerHeight_starkShapePinned_le`,
     `tensorChallenges_pshape_le_of_bounds`, `tensorChallenges_pshape_le_of_maxOpeningsBound`.
   * `roundErrP_le_133`, `rbrSound_pcsTensorP_v6_553_133`, `rbrSound_sdoomedPinned_v6_553_133`.
3. **Classical ROM & keyed byte-level soundness at `(3 / 4) / 2 ^ 133`**:
   * `soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133` and `_digest32` (`≤ N / 2 ^ 128`).
   * `soundness_pinnedFixed_v6_553_133_sq` (works for any `sys.maxLogDegree`, including decoded keys
     with `sys.maxLogDegree = 30`).
   * `verifyBytesPinned_soundness_v6_553_keyed_133_bounded` (arbitrary `P.bounds.rows`, per-header
     `logDegrees ≤ 23`) and `verifyBytesPinned_soundness_v6_553_keyed_133` (`P.bounds.rows ≤ 2 ^ 23`,
     same event as `VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-! ## 1. Generalized Bit-Target Johnson Tensor PCS (`θ = 553 / 1024`, `E = 133`) -/

section Pcs133

/-- `(lb = 2, q ≥ 128, queryPow = 20)` at `θ = 553 / 1024` (`133.36` query bits):
`(553 / 1024) ^ q / 2 ^ 20 ≤ (3 / 4) / 2 ^ 133` for every `q ≥ 128`. -/
theorem johnson_553_1024_ge_128_pow20_le_three_quarters_133 {q : ℕ} (hq : 128 ≤ q) :
    ((553 / 1024 : ℝ) ^ q) / (2 : ℝ) ^ 20 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  have hmono : (553 / 1024 : ℝ) ^ q ≤ (553 / 1024 : ℝ) ^ 128 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have h553 : (553 : ℕ) ^ 128 * 4 ≤ 3 * 2 ^ 1167 := by
    have h32 : (553 : ℕ) ^ 32 * 100 ≤ 148 * (2 ^ 145 * 2 ^ 146) := by norm_num
    rw [← pow_add, show 145 + 146 = 291 by decide] at h32
    have hpow := Nat.pow_le_pow_left h32 4
    have h148 : (148 : ℕ) ^ 4 * 4 ≤ 24 * 100 ^ 4 := by norm_num
    have h24 : 24 * 2 ^ 1164 = 3 * 2 ^ 1167 := by
      have : (24 : ℕ) = 3 * 2 ^ 3 := by decide
      rw [this, mul_assoc, ← pow_add]
    have hmul : (553 : ℕ) ^ 128 * 100 ^ 4 * 4 ≤ 3 * 100 ^ 4 * 2 ^ 1167 := by
      calc (553 : ℕ) ^ 128 * 100 ^ 4 * 4
          = ((553 ^ 32 * 100) ^ 4) * 4 := by rw [mul_pow, ← pow_mul]
        _ ≤ ((148 * 2 ^ 291) ^ 4) * 4 := Nat.mul_le_mul_right 4 hpow
        _ = (148 ^ 4 * 4) * 2 ^ 1164 := by rw [mul_pow, ← pow_mul, mul_right_comm]
        _ ≤ (24 * 100 ^ 4) * 2 ^ 1164 := Nat.mul_le_mul_right _ h148
        _ = 100 ^ 4 * (24 * 2 ^ 1164) := by rw [mul_comm 24 (100 ^ 4), mul_assoc]
        _ = 100 ^ 4 * (3 * 2 ^ 1167) := by rw [h24]
        _ = 3 * 100 ^ 4 * 2 ^ 1167 := by rw [← mul_assoc, mul_comm (100 ^ 4) 3]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (100 : ℕ) ^ 4 by decide)
    calc (100 : ℕ) ^ 4 * (553 ^ 128 * 4) = 553 ^ 128 * 100 ^ 4 * 4 := by
          rw [← mul_assoc, mul_comm (100 ^ 4) (553 ^ 128)]
      _ ≤ 3 * 100 ^ 4 * 2 ^ 1167 := hmul
      _ = 100 ^ 4 * (3 * 2 ^ 1167) := by rw [mul_comm 3 (100 ^ 4), mul_assoc]
  have h128 : ((553 / 1024 : ℝ) ^ 128) / (2 : ℝ) ^ 20 = (553 : ℝ) ^ 128 / (2 : ℝ) ^ 1300 := by
    rw [div_pow, div_div, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
  have h1300 : (2 : ℝ) ^ 1300 = (2 : ℝ) ^ 1167 * (2 : ℝ) ^ 133 := by rw [← pow_add]
  have hbase : ((553 / 1024 : ℝ) ^ 128) / (2 : ℝ) ^ 20 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
    rw [h128, h1300, div_le_div_iff₀ (by positivity) (by positivity)]
    have h553_r : (553 : ℝ) ^ 128 * 4 ≤ 3 * (2 : ℝ) ^ 1167 := by exact_mod_cast h553
    have hdiv : (553 : ℝ) ^ 128 ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ 1167 := by
      generalize (553 : ℝ) ^ 128 = a at h553_r ⊢
      generalize (2 : ℝ) ^ 1167 = b at h553_r ⊢
      linarith
    have hpos133 : (0 : ℝ) ≤ (2 : ℝ) ^ 133 := by positivity
    calc (553 : ℝ) ^ 128 * (2 : ℝ) ^ 133
        ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ 1167) * (2 : ℝ) ^ 133 := mul_le_mul_of_nonneg_right hdiv hpos133
      _ = 3 / 4 * ((2 : ℝ) ^ 1167 * (2 : ℝ) ^ 133) := by rw [mul_assoc]
  exact (div_le_div_of_nonneg_right hmono (by positivity)).trans hbase

/-- Profile-driven Tier-2 full-Goldilocks `RbrSound` for binary-arity tensor FRI over `Fp3Model`
at an arbitrary bit target `E : ℕ` (per-round error `(3 / 4) / 2 ^ E`). -/
theorem rbrSound_pcsTensor_johnson_log_of_profile_bits
    (E lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ)
    (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤
        (3 / 4 : ℝ) / (2 : ℝ) ^ E)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : (2 * q ^ 2 * p * 2 ^ lb + q ^ 3 + 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (Cryptix.CertiFRI.P3.Exec.curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ E * Kmax *
      (Cryptix.CertiFRI.P3.Exec.curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3)
    (hβ_exact : 4 * 2 ^ E *
      (2 * Cryptix.CertiFRI.P3.Exec.curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * LJ_ub) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ E) := by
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
      (Goldilocks.order : ℝ) ^ 3 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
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
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ E * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        ((Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
          (2 : ℝ) ^ E) =
        4 * (2 : ℝ) ^ E * (Kmax : ℝ) * ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) *
          (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hεβ : (2 * cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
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
    have hβ_r : (4 : ℝ) * (2 : ℝ) ^ E * (2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hβ_exact
    have hmul : (4 * (B : ℝ)) *
        ((2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) / (B : ℝ) * (2 : ℝ) ^ Hmax * (2 : ℝ) ^ E) =
        4 * (2 : ℝ) ^ E * (2 * (Cd : ℝ) + (B : ℝ) * (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hβ_r) (by positivity)
  exact rbrSound_pcsTensor_johnson_log params shape (hmax.trans hmax32) hheight
    hθ0 hθ1 hgap hcT0 hT hKM hεα hεβ hq

/-- **133-Bit Unconditional Johnson `RbrSound` for binary-arity tensor FRI (`v6`, `θ = 553 / 1024`)**:
holds for all shapes with `logMaxHeight ≤ 25` (trace log-degree `≤ 23`) and `kCol + kOpen ≤ 26`,
with round error literally `(3 / 4) / 2 ^ 133` and zero unproven proximity assumptions. -/
theorem rbrSound_pcsTensor_johnson_log_v6_553_133 (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 128 ≤ params.numQueries) (hqpow : params.queryPowBits = 20)
    (hmax : logMaxHeight params.logBlowup shape ≤ 25)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 26) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans (by decide))
    let P := modelParams goldilocksExt3_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (553 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensor_johnson_log_of_profile_bits 133 2 553 1024 13 36 4 25 26 params shape
      hbl (by decide) hmax (by decide) hheight hk
      (by rw [hqpow]; exact johnson_553_1024_ge_128_pow20_le_three_quarters_133 hqn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)
      (by unfold Cryptix.CertiFRI.P3.Exec.curveListRatioBound Goldilocks.order; norm_num)

end Pcs133

/-! ## 2. Pinned Shape Challenge Helpers -/

section PinnedChallengeBounds

private theorem foldr_max_le_of_forall' {l : List ℕ} {bound : ℕ}
    (h : ∀ x ∈ l, x ≤ bound) : l.foldr max 0 ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem maxOpeningsPerHeight_le_length_pointRefs' (lb : ℕ) (shape : ClaimShape) :
    maxOpeningsPerHeight lb shape ≤ (pointRefs lb shape).length := by
  unfold maxOpeningsPerHeight
  refine foldr_max_le_of_forall' fun len hlen => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hlen
  exact List.length_filter_le _ _

/-- `maxWidth` of `starkShapePinned` equals `maxWidth` of `starkShape` (same matrices up to
point counts). -/
theorem maxWidth_starkShapePinned_eq {F D : Type} (sys : System F D) (d : ℕ) (active : Array Bool)
    (logDegrees : Array ℕ) :
    maxWidth (starkShapePinned sys d active logDegrees) =
      maxWidth (starkShape sys d active logDegrees) := by
  have h := congrArg (fun s : List (List (ℕ × ℕ)) => s.flatten.map Prod.snd)
    (forget_starkShapePinned sys d active logDegrees)
  simp only [← List.map_flatten, List.map_map] at h
  unfold maxWidth
  rw [show (fun m : MatrixShape => m.width) = Prod.snd ∘ shapeForget from rfl,
    ← List.map_map, ← List.map_map]
  exact congrArg (List.foldr max 0) (by simpa only [List.map_map] using h)

/-- Every matrix in `starkShapePinned` has width at most `maxWidthBound sys d`. -/
theorem maxWidth_starkShapePinned_le {F D : Type} (sys : System F D) (d : ℕ) {active : Array Bool}
    (hact : active.size ≤ sys.circuits.size) (logDegrees : Array ℕ) :
    maxWidth (starkShapePinned sys d active logDegrees) ≤ maxWidthBound sys d := by
  rw [maxWidth_starkShapePinned_eq]
  exact maxWidth_starkShape_le sys d hact logDegrees

/-- Every height of `starkShapePinned` has at most `9 * sys.circuits.size` opening points
(`3` main + `2` stage2 + `1` quotient + `3` fixed per circuit). -/
theorem maxOpeningsPerHeight_starkShapePinned_le {F D : Type} (sys : System F D) (d : ℕ)
    {active : Array Bool} (hact : active.size ≤ sys.circuits.size) (logDegrees : Array ℕ) :
    maxOpeningsPerHeight sys.fri.logBlowup (starkShapePinned sys d active logDegrees) ≤
      9 * sys.circuits.size := by
  refine (maxOpeningsPerHeight_le_length_pointRefs' _ _).trans ?_
  rw [length_pointRefs_eq]
  have hact_le : (activeIndices active).length ≤ sys.circuits.size := by
    calc (activeIndices active).length ≤ (List.range active.size).length := List.length_filter_le _ _
      _ = active.size := List.length_range
      _ ≤ sys.circuits.size := hact
  have htrace : ∀ (w : ℕ → ℕ) (np : ℕ),
      ((traceShapes (activeIndices active) logDegrees w np).map (·.numPoints)).sum =
        (activeIndices active).length * np := fun w np => by
    unfold traceShapes
    rw [List.map_map]
    have hconst : ((activeIndices active).zipIdx.map
        ((fun x : MatrixShape => x.numPoints) ∘ fun p => ⟨logDegrees.getD p.2 0, w p.1, np⟩)) =
        List.replicate (activeIndices active).length np := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    rw [hconst, List.sum_replicate, smul_eq_mul]
  have hfixed : ((fixedShapesPinned sys (activeIndices active) logDegrees).map
      (·.numPoints)).sum ≤ 3 * sys.circuits.size := by
    unfold fixedShapesPinned
    have hle : ∀ (l : List ℕ),
        ((l.filterMap fun ci =>
          if (sys.preprocessedIndices.getD ci none).isNone then none
          else match (activeIndices active).idxOf? ci with
            | some pos => some (MatrixShape.mk (logDegrees.getD pos 0)
                (sys.circuits.getD ci default).preprocessedWidth 3)
            | none => some (MatrixShape.mk
                (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
                (sys.circuits.getD ci default).preprocessedWidth 1)).map (·.numPoints)).sum ≤
        3 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons ci l ih =>
        rw [List.filterMap_cons]
        by_cases hn : (sys.preprocessedIndices.getD ci none).isNone
        · rw [ite_eq_left hn]
          dsimp only
          rw [List.length_cons]
          omega
        · rw [ite_eq_right hn]
          cases (activeIndices active).idxOf? ci <;>
            simp only [List.map_cons, List.sum_cons, List.length_cons] <;> omega
    have h := hle (List.range sys.circuits.size)
    rwa [List.length_range] at h
  rw [starkShapePinned, List.flatten_append, List.map_append, List.sum_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    List.sum_append, htrace]
  cases sys.preprocessedCommit
  · simp only [List.flatten_nil, List.map_nil, List.sum_nil]; omega
  · simp only [List.flatten_singleton]; omega

/-- Static system bounds `maxWidthBound sys 3` and `9 * sys.circuits.size` imply the tensor
challenge cap `kCol + kOpen ≤ K` for every `SupportedP` shard. -/
theorem tensorChallenges_pshape_le_of_bounds {D : Type} [Inhabited D] [DecidableEq D]
    (sys : System Goldilocks D) {K : ℕ}
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ K)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ K := by
  have h1 : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) ≤
      tensorNumChallenges (maxWidthBound sys 3) :=
    tensorNumChallenges_mono (maxWidth_starkShapePinned_le sys 3 hs.active.le v.hdr.logDegrees)
  have h2 : tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
      tensorNumChallenges (9 * sys.circuits.size) :=
    tensorNumChallenges_mono
      (maxOpeningsPerHeight_starkShapePinned_le sys 3 hs.active.le v.hdr.logDegrees)
  omega

/-- Doubling the argument increases `tensorNumChallenges` by at most `1`. -/
theorem tensorNumChallenges_two_mul_le (n : ℕ) :
    tensorNumChallenges (2 * n) ≤ tensorNumChallenges n + 1 := by
  unfold tensorNumChallenges
  split_ifs with h1 h2
  · omega
  · omega
  · rcases n with _ | _ | n
    · omega
    · decide
    · omega
  · have hsub : 2 * n - 1 ≤ 2 * (n - 1) + 1 := by omega
    have hlog : Nat.log2 (2 * n - 1) ≤ Nat.log2 (n - 1) + 1 := by
      have hpos : 0 < n - 1 := by omega
      have hlt : 2 * n - 1 < 2 ^ (Nat.log2 (n - 1) + 2) := by
        have hself : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
        rw [pow_succ']
        omega
      have hle := Nat.log2_self_le (show 2 * n - 1 ≠ 0 by omega)
      by_contra hgt
      have hge : Nat.log2 (n - 1) + 2 ≤ Nat.log2 (2 * n - 1) := by omega
      have hpow : 2 ^ (Nat.log2 (n - 1) + 2) ≤ 2 ^ Nat.log2 (2 * n - 1) :=
        Nat.pow_le_pow_right two_pos hge
      omega
    omega

/-- Convenience helper using `maxWidthBound sys 3` and `maxOpeningsBound sys` (`= 7 * #circuits`):
since `9 * #circuits ≤ 2 * (7 * #circuits)`, `kColBound + kOpenBound + 1 ≤ K` suffices for
every `SupportedP` shard. -/
theorem tensorChallenges_pshape_le_of_maxOpeningsBound {D : Type} [Inhabited D] [DecidableEq D]
    (sys : System Goldilocks D) {K : ℕ}
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (maxOpeningsBound sys) + 1 ≤ K)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ K := by
  refine tensorChallenges_pshape_le_of_bounds sys ?_ v hs
  have h9 : 9 * sys.circuits.size ≤ 2 * maxOpeningsBound sys := by
    unfold maxOpeningsBound; omega
  have hle := (tensorNumChallenges_mono h9).trans
    (tensorNumChallenges_two_mul_le (maxOpeningsBound sys))
  omega

end PinnedChallengeBounds

/-! ## 3. Pinned Round Error, Shard PCS, and Full State `RbrSound` at `(3 / 4) / 2 ^ 133` -/

section Pinned133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- Arbitrary bit-target version of `mul_div_card_le_128`. -/
theorem mul_div_card_le_bits {E L x p d card : ℕ} (h : 4 * 2 ^ E * (L * x) ≤ 3 * p ^ d)
    (hcard : card = p ^ d) (hpos : 0 < card) :
    (L : ℝ) * ((x : ℝ) / card) ≤ (3 / 4 : ℝ) / 2 ^ E := by
  have hP : (0 : ℝ) < (card : ℝ) := by exact_mod_cast hpos
  have hT : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ hP hT]
  have h' : ((4 * 2 ^ E * (L * x) : ℕ) : ℝ) ≤ ((3 * card : ℕ) : ℝ) := by
    rw [hcard]; exact_mod_cast h
  push_cast at h'
  linarith

/-- Arbitrary bit-target version of `div_card_le_128`. -/
theorem div_card_le_bits {E x p d card : ℕ} (h : 4 * 2 ^ E * x ≤ 3 * p ^ d)
    (hcard : card = p ^ d) (hpos : 0 < card) :
    (x : ℝ) / card ≤ (3 / 4 : ℝ) / 2 ^ E := by
  have h1 := mul_div_card_le_bits (E := E) (L := 1) (by rwa [one_mul]) hcard hpos
  rwa [Nat.cast_one, one_mul] at h1

omit [Inhabited D] [DecidableEq D] in
/-- Arbitrary bit-target version of `roundErrJ_le_128`. -/
theorem roundErrJ_le_bits (E : ℕ) (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ E * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ E * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ E) i ≤ (3 / 4 : ℝ) / 2 ^ E := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ E * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ E * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h
    linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
/-- **Pinned round error bound at `(3 / 4) / 2 ^ 133`**: every round error of `roundErrP`
over `GoldilocksExt3` is at most `(3 / 4) / 2 ^ 133` under the 133-bit numeric inequalities. -/
theorem roundErrP_le_133 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (L.choose 2 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hpos : 0 < Fintype.card Fp3Model := Fintype.card_pos
  have hJ0 : ∀ j < 2, roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 133) j = 0 := fun j hj => by
    unfold roundErrJ; exact ite_eq_left hj
  unfold roundErrP pinPrefixErr
  split_ifs with h0 h1 h2
  · subst h0
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_bits hpin Fp3Model.card_fp3Model hpos
  · subst h1
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_bits hβ Fp3Model.card_fp3Model hpos
  · subst h2
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_bits hγ Fp3Model.card_fp3Model hpos
  · rw [zero_add]
    exact roundErrJ_le_bits 133 sys L hC hZ (i - 1)

omit [Inhabited D] [DecidableEq D] in
/-- **The 133-bit tensor PCS bound at the pinned shape (`θ = 553 / 1024`)**, for every
`SupportedP` shard of a `v6` system with `sys.maxLogDegree ≤ 23` (so `logMaxHeight ≤ 25`)
and `kCol + kOpen ≤ 26`. -/
theorem rbrSound_pcsTensorP_v6_553_133 (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 D Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs)
          (553 / 1024) hs.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorP_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 25 := by
    have := hs.height; omega
  have hheight : sys.fri.logFinalHeight ≤
      logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) :=
    (hs.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  have hkv : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ 26 := by
    rw [hbl]; exact hk v hs
  exact rbrSound_pcsTensor_johnson_log_v6_553_133 sys.fri (v.pshape starkModel sys) hbl hqn
    hqpow hmax hheight hkv

/-- **Direct 133-bit `RbrSound` of the full pinned batch state function `sdoomedPinnedL`** at
`θ = 553 / 1024` (`L = 7`, `C(7, 2) = 21`) with uniform round error `(3 / 4) / 2 ^ 133`.
Directly plugs into QROM-64 BCS lifting (`Cryptix.CertiFRI.Qrom.v6_qrom_q1_bound_cms19`). -/
theorem rbrSound_sdoomedPinned_v6_553_133 {fslots slots width : ℕ}
    (sys : System Goldilocks D) (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 D Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (fun i (t : Transcript (IMsg Goldilocks GoldilocksExt3 D Fp3Model)
          (UTensorChal Fp3Model fslots slots width) i) =>
        sdoomedPinnedL starkModel sys V (553 / 1024) B
          (pinPcsBin starkModel sys (553 / 1024)) t.msgs (chalsOf t))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 133) := by
  have hstep := pinPcsStep_bin (fslots := fslots) (slots := slots) (width := width)
    (M := starkModel) (sys := sys) (θ := 553 / 1024) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
    (by positivity) hfslots hslots hwidth hcommit hquery
    (fun v hs => rbrSound_pcsTensorP_v6_553_133 sys hbl hqn hqpow hdeg hk v hs)
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hbl]; norm_num
  have herr := roundErrP_le_133 sys B 7 hC hZ hβ hγ
    (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin)
  intro i _ t m hd
  have h := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V) (θ := 553 / 1024)
    (B := B) (Pd := pinPcsBin starkModel sys (553 / 1024)) (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
    (by positivity) (by norm_num) (by norm_num) (by rw [hbl]; norm_num) hL7 hfslots hstep
    ((length_chalsOfT t).trans t.length_msgs.symm) m hd
  rw [t.length_msgs] at h
  exact h.mono_right (herr i)

end Pinned133

/-! ## 4. Classical ROM Soundness at `(3 / 4) / 2 ^ 133` -/

section PinnedStark133

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Constraints, pinning and lookup balance for the pinned batch verifier at `v6`
(`θ = 553 / 1024`, `L = 7`, `C(7, 2) = 21`) over `GoldilocksExt3`**, with per-query error
`(3 / 4) / 2 ^ 133`: `≤ N · (3 / 4) / 2 ^ 133 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133 (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 D Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (553 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPinnedPrunedSpongeJ s₀ starkModel sys (553 / 1024) B hplain
    Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hbl]; norm_num) (L := 7) (by rw [hbl]; norm_num) (by positivity)
    hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_553_133 sys hbl hqn hqpow hdeg hk v hs)
    (roundErrP_le_133 sys B 7 hC hZ hβ hγ (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin))
    (by positivity) hadv attempt

/-- **The pinned batch verifier at `v6` (`θ = 553 / 1024`) with the 32-byte digest (`Digest`),
literal `N / 2 ^ 128` bound** for `N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model, SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 2 (v.pshape starkModel sys)) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (553 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans (soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133 B s₀ sys hbl hqn hqpow
    hdeg hk hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit hquery
    hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  have h133_le_128 : ((3 / 4 : ℝ) / 2 ^ 133) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
    have hpow : (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 133 :=
      pow_le_pow_right₀ one_le_two (by decide)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  exact (Budget128.mul_add_le_mul_add (Nat.cast_nonneg _) h133_le_128).trans
    (Budget128.digest32_budget_nat hQ)

end PinnedStark133

/-! ## 5. Keyed Fixed-Trace & Byte-Level Soundness at `(3 / 4) / 2 ^ 133`

Decoded wire keys (`Key.toPinnedSystem`) set `sys.maxLogDegree := twoAdicity - logBlowup = 30`.
To make the 133-bit keyed byte-level theorem **non-vacuous** on real decoded keys (while keeping
the 133-bit PCS domain cap `logMaxHeight ≤ 25`, i.e., trace log-degree `≤ 23`), we guard the PCS
state with `pinPcsBinH` and filter the batch variant (`maxLogDegVariant`) to preambles whose
active trace log-degrees are at most `23` (which holds automatically for every accepted batch
whenever `P.bounds.rows ≤ 2 ^ 23`). -/

section Keyed133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- Height- and challenge-guarded binary opening state: enforces `PcsDoomedP` on shards with
`logMaxHeight ≤ Hmax` and `kCol + kOpen ≤ Kmax`, and is vacuous outside. -/
def pinPcsBinH {fslots slots width : ℕ} (sys : System Goldilocks D) (Hmax Kmax : ℕ) (θ : ℝ) :
    PinPcsState starkModel sys fslots slots width :=
  fun z0 v hs msgs chals =>
    logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ Hmax →
    tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
        Kmax →
    PcsDoomedP msgs chals θ z0 hs

private theorem pcsDoomedP_iff' {fslots slots width : ℕ} {sys : System Goldilocks D}
    {msgs : List (IMsg Goldilocks GoldilocksExt3 D Fp3Model)}
    {chals : List (UTensorAns Fp3Model fslots slots width)}
    {θ : ℝ} {z0 : GoldilocksExt3} {v : ShardView Goldilocks GoldilocksExt3 D Fp3Model}
    {hs : SupportedP starkModel sys v} {n : ℕ}
    (hn : min (msgs.length - 4) (hs.params.rounds + 2) = n) :
    PcsDoomedP msgs chals θ z0 hs ↔
      grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs) θ
          hs.params.queries) n
        (pcsTP msgs chals z0 hs n) := by
  subst hn; rfl

/-- **One round of `pinPcsBinH` at `θ = 553 / 1024`, `Hmax = 25`, `Kmax = 26`** has error at most
`(3 / 4) / 2 ^ 133` for EVERY `v6` system (regardless of `sys.maxLogDegree`). -/
theorem pinPcsStep_binH_v6_553_133 {fslots slots width : ℕ} (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width) :
    PinPcsStep
      (pinPcsBinH (fslots := fslots) (slots := slots) (width := width) sys 25 26 (553 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 133) := by
  intro z0 v hs msgs chals m hm hc hprev
  have hnone : FractionLE (fun _ : UTensorAns Fp3Model fslots slots width => False)
      ((3 / 4 : ℝ) / 2 ^ 133) :=
    FractionLE.false.mono_right (by positivity)
  by_cases hH : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 25
  swap
  · exact hnone.mono_left fun c hc' => hc' fun hH' _ => absurd hH' hH
  by_cases hK : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ 26
  swap
  · exact hnone.mono_left fun c hc' => hc' fun _ hK' => absurd hK' hK
  have hpcs : RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs)
          (553 / 1024) hs.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
    refine rbrSound_pcsTensorP_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
    obtain ⟨mx, hmx⟩ := List.exists_mem_of_ne_nil _ hne
    have hheight : sys.fri.logFinalHeight ≤
        logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) :=
      (hs.final mx hmx).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hmx)
    exact rbrSound_pcsTensor_johnson_log_v6_553_133 sys.fri (v.pshape starkModel sys) hbl hqn
      hqpow hH hheight hK
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  rcases Nat.lt_or_ge (msgs.length - 4) (hs.params.rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs)
          (553 / 1024) hs.params.queries) j
        (pcsTP msgs chals z0 hs j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensor_zero _ _ _ _ _ _)
      · exact (pcsDoomedP_iff' (by omega)).mp (hprev (by omega) hH hK)
    have hbits : powBits sys.fri (v.pshape starkModel sys) j ≤ width := by
      unfold powBits; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
          fslots :=
      hs.cap.trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
    have hbound := fractionLE_pcsChalTensor (fslots := fslots) (slots := slots) (width := width)
      hs.params (maxWidth (v.pshape starkModel sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys))
      (powBits sys.fri (v.pshape starkModel sys)) j hfslots_v hfpos hslots hbits (hs.two.trans hwidth)
      (hpcs j (by omega) (pcsTP msgs chals z0 hs j) (pcsMsgP (msgs ++ [m]) z0 hs j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' fun _ _ => ?_
    refine (pcsDoomedP_iff' (n := j + 1) (by omega)).mpr ?_
    rw [pcsTP_append_succ z0 hs m c hj' (hc.trans hj')]
    exact hgd
  · refine hnone.mono_left fun c hc' => hc' fun _ _ => ?_
    refine (pcsDoomedP_iff' (n := hs.params.rounds + 2) (by omega)).mpr ?_
    rw [pcsTP_append z0 hs m c (hs.params.rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedP_iff' (by omega)).mp (hprev (by omega) hH hK)

/-- **Filtered batch variant** decoding only preambles whose active trace log-degrees in every
shard are at most `Dmax`. -/
noncomputable def maxLogDegVariant (sys : System Goldilocks D) (B : Bounds) (N Dmax : ℕ) :
    Variant Goldilocks GoldilocksExt3 D where
  dec0 m :=
    match (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m with
    | some pre =>
      if ∀ hdr ∈ pre.headers, ∀ pos < (activeIndices hdr.active).length,
          hdr.logDegrees.getD pos 0 ≤ Dmax then
        some pre
      else none
    | none => none
  shard := (batchVariant (EF := GoldilocksExt3) sys B N).shard

omit [Inhabited D] [DecidableEq D] in
private theorem maxLogDegVariant_dec0_spec {sys : System Goldilocks D} {B : Bounds} {N Dmax : ℕ}
    {m : RawMsg Goldilocks GoldilocksExt3 D} {pre : BatchPreamble Goldilocks D}
    (h : (maxLogDegVariant sys B N Dmax).dec0 m = some pre) :
    (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m = some pre ∧
      ∀ hdr ∈ pre.headers, ∀ pos < (activeIndices hdr.active).length,
        hdr.logDegrees.getD pos 0 ≤ Dmax := by
  unfold maxLogDegVariant at h
  dsimp only at h
  cases hbv : (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m with
  | none => simp [hbv] at h
  | some pre' =>
    rw [hbv] at h
    dsimp only at h
    split_ifs at h with hdeg
    cases h
    exact ⟨rfl, hdeg⟩

omit [Inhabited D] [DecidableEq D] in
private theorem maxLogDegVariant_dec0_eq {sys : System Goldilocks D} {B : Bounds} {N Dmax : ℕ}
    {m : RawMsg Goldilocks GoldilocksExt3 D} {pre : BatchPreamble Goldilocks D}
    (hbv : (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m = some pre)
    (hdeg : ∀ hdr ∈ pre.headers, ∀ pos < (activeIndices hdr.active).length,
        hdr.logDegrees.getD pos 0 ≤ Dmax) :
    (maxLogDegVariant sys B N Dmax).dec0 m = some pre := by
  unfold maxLogDegVariant
  simp only [hbv, ite_eq_left hdeg]

/-- Every active trace log-degree in a preamble with `preambleRows (fun _ => 1) sys pre ≤ 2 ^ Dmax`
is at most `Dmax`. -/
theorem activeLogDegrees_le_of_preambleRows {F D : Type} {sys : System F D}
    {pre : BatchPreamble F D} {Dmax : ℕ}
    (hrows : Admissible.preambleRows (fun _ => 1) sys pre ≤ 2 ^ Dmax) :
    ∀ hdr ∈ pre.headers, ∀ pos < (activeIndices hdr.active).length,
      hdr.logDegrees.getD pos 0 ≤ Dmax := by
  intro hdr hhdr pos hpos
  have hhdr_le : Admissible.headerRows (fun _ => 1) sys hdr ≤
      Admissible.preambleRows (fun _ => 1) sys pre :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hhdr, rfl⟩)
  have hmem_zip : ((activeIndices hdr.active)[pos], pos) ∈ (activeIndices hdr.active).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hpos)
  have hterm_le : 2 ^ hdr.logDegrees.getD pos 0 * 1 ≤
      Admissible.headerRows (fun _ => 1) sys hdr :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨((activeIndices hdr.active)[pos], pos), hmem_zip, rfl⟩)
  have hpow : 2 ^ hdr.logDegrees.getD pos 0 ≤ 2 ^ Dmax := by omega
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp hpow

/-- If every active trace log-degree of `hdr` and every fixed-trace `Nat.log2 preprocessedHeight`
of `sys` is at most `Dmax`, then `logMaxHeight lb (starkShapePinned sys d hdr.active hdr.logDegrees) ≤ Dmax + lb`. -/
theorem logMaxHeight_starkShapePinned_le_of_bounds {F D : Type} (sys : System F D) (d lb Dmax : ℕ)
    {active : Array Bool} {logDegrees : Array ℕ}
    (hact : ∀ pos < (activeIndices active).length, logDegrees.getD pos 0 ≤ Dmax)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax) :
    logMaxHeight lb (starkShapePinned sys d active logDegrees) ≤ Dmax + lb := by
  rw [logMaxHeight_starkShapePinned]
  unfold logMaxHeight
  refine foldr_max_le_of_forall' fun h hh => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hh
  have hmdeg : m.logDegree ≤ Dmax := by
    rw [starkShape, List.flatten_append, List.mem_append] at hm
    rcases hm with hm | hm
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hm
        have hlt : pos < (activeIndices active).length := by
          have := List.mem_zipIdx_iff_getElem?.mp hp
          exact (List.getElem?_eq_some_iff.mp this).1
        exact hact pos hlt
      · obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hm
        have hlt : pos < (activeIndices active).length := by
          have := List.mem_zipIdx_iff_getElem?.mp hp
          exact (List.getElem?_eq_some_iff.mp this).1
        exact hact pos hlt
      · obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := List.mem_map.mp hm
        have hlt : pos < (activeIndices active).length := by
          have := List.mem_zipIdx_iff_getElem?.mp hp
          exact (List.getElem?_eq_some_iff.mp this).1
        exact hact pos hlt
    · split at hm
      · simp only [List.flatten_singleton, fixedShapes, List.mem_filterMap] at hm
        obtain ⟨ci, -, hopt⟩ := hm
        split_ifs at hopt
        cases hidx : (activeIndices active).idxOf? ci with
        | some pos =>
          rw [hidx] at hopt
          cases hopt
          have hlt : pos < (activeIndices active).length := by
            have := List.idxOf?_eq_some_iff.mp hidx
            exact this.1
          exact hact pos hlt
        | none =>
          rw [hidx] at hopt
          cases hopt
          exact hpreH ci
      · cases hm
  omega

/-- Under `maxLogDegVariant sys B N 23`, `pinPcsBinH ... 25 26` implies `pinPcsBin` whenever
every fixed trace has `Nat.log2 preprocessedHeight ≤ 23` and `kCol + kOpen ≤ 26`. -/
theorem sdoomedPinnedL_pinPcsBin_of_pinPcsBinH {fslots slots width : ℕ}
    (sys : System Goldilocks D) (B : Bounds) (N : ℕ) (θ : ℝ)
    (hbl : sys.fri.logBlowup = 2)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (msgs : List (IMsg Goldilocks GoldilocksExt3 D Fp3Model))
    (chals : List (UTensorAns Fp3Model fslots slots width)) :
    sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N 23) θ B
      (pinPcsBinH sys 25 26 θ) msgs chals →
    sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N 23) θ B
      (pinPcsBin starkModel sys θ) msgs chals := by
  rintro ⟨hpref, hsh⟩
  refine ⟨hpref, fun pre hdec hpre h3 hdr hh hs hcf => ?_⟩
  obtain ⟨h1, h2⟩ := hsh pre hdec hpre h3 hdr hh hs hcf
  refine ⟨h1, fun h4 => ⟨(h2 h4).1, fun h5 hck => ?_⟩⟩
  have hdeg := (maxLogDegVariant_dec0_spec hdec).2 hdr (Array.mem_of_getElem? hh)
  have hH : logMaxHeight sys.fri.logBlowup ((tViewOf starkModel (shiftP msgs) (chals.drop 1) hdr).pshape
      starkModel sys) ≤ 25 := by
    have := logMaxHeight_starkShapePinned_le_of_bounds sys 3 sys.fri.logBlowup 23 hdeg hpreH
    rw [hbl] at this ⊢
    exact this
  have hK := tensorChallenges_pshape_le_of_bounds sys hk _ hs
  exact (h2 h4).2 h5 hck hH hK

/-- The family of `maxLogDegVariant` pinned states over `sys.withFixedCommit d`. -/
def sdoomedPinnedFamH {fslots slots width : ℕ} (sys : System Goldilocks D) (θ : ℝ)
    (B : Bounds) (N : ℕ) (d : D)
    (msgs : List (IMsg Goldilocks GoldilocksExt3 D Fp3Model))
    (chals : List (UTensorAns Fp3Model fslots slots width)) : Prop :=
  sdoomedPinnedL starkModel (sys.withFixedCommit d)
    (maxLogDegVariant (sys.withFixedCommit d) B N 23) θ B
    (pinPcsBinH (sys.withFixedCommit d) 25 26 θ) msgs chals

/-- `sdoomedPinnedFamH` is keyed by `fixedKeyOf` (since `maxLogDegVariant` refines
`batchVariant`). -/
theorem keyedFamily_sdoomedPinnedFamH {fslots slots width : ℕ} (sys : System Goldilocks D)
    (θ : ℝ) (B : Bounds) (N : ℕ) :
    KeyedFamily (sdoomedPinnedFamH (fslots := fslots) (slots := slots) (width := width)
      sys θ B N) (fixedKeyOf (EF := GoldilocksExt3) sys) where
  nil := fixedKeyOf_nil sys
  vacuous d msgs chals hk := by
    refine ⟨fun pre hdec _ _ _ =>
        absurd (fixedKeyOf_of_dec0 sys B N (maxLogDegVariant_dec0_spec hdec).1) hk,
      fun pre hdec _ => ?_⟩
    refine absurd (fixedKeyOf_of_dec0 sys B N (maxLogDegVariant_dec0_spec hdec).1) ?_
    unfold rawAt
    rw [getElem?_shiftP_zero]
    exact hk

/-- Deterministic pruned-sponge batch soundness in a good log of `sdoomedPinnedL` with
`maxLogDegVariant sys B N 23` and `pinPcsBinH sys 25 26`. -/
theorem verifyBatchPinnedPrunedSpongeJ_good_maxLogDeg {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (θ : ℝ) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : Fp3Model) = (b : Fp3Model) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N 23) θ B
        (pinPcsBinH sys 25 26 θ)) s₀
      (pinnedSpongeMaxSteps B 32) l)
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned Goldilocks GoldilocksExt3 D)
    {l₀ : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ starkModel sys B false
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdeg23 : ∀ hdr ∈ a.batch.preamble.headers,
      ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) :
    ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f a := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS starkModel.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg Goldilocks GoldilocksExt3 D := batchFirstMessage sys pre
  set pm : RawMsg Goldilocks GoldilocksExt3 D := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader Goldilocks D)
      (proof : Proof Goldilocks GoldilocksExt3 D (PrunedPaths D) (PrunedPaths D)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned false (prunedMmcs (inputHasher starkModel.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher starkModel.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader Goldilocks D)
      (proof : Proof Goldilocks GoldilocksExt3 D (PrunedPaths D) (PrunedPaths D)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
    obtain ⟨k, hk'⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk'
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk' hproof
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.covered.claims h hh).1
      (hcov.covered.claims h hh).2
  have hdec : (maxLogDegVariant sys B N 23).dec0 m0 = some pre :=
    maxLogDegVariant_dec0_eq (batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base hN hcast hpre)
      hdeg23
  have hdigs := digestsIn_batchFirstMessageS (EF := GoldilocksExt3) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := GoldilocksExt3) sys B hcov.covered.shards
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsAll (Array.getElem_mem h0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  have hone : ∀ (i : ℕ) (hdr : ShardHeader Goldilocks D)
      (proof : Proof Goldilocks GoldilocksExt3 D (PrunedPaths D) (PrunedPaths D)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      ¬ ConstraintFailJW starkModel sys (PinOk sys (starkModel.ext.toModel
            (pinnedChalsOf s₀ starkModel sys f a).1) (pinVals starkModel (a.pinned.getD i #[]))) θ
          (starkModel.baseRows (spongeCommittedRow l))
          proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.1)
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.2)
          (starkModel.ext.toModel (claimsAccumulator (pinnedChalsOf s₀ starkModel sys f a).2.1
            (pinnedChalsOf s₀ starkModel sys f a).2.2 hdr.claims).2)
          (proof.intermediateAccumulators.map starkModel.ext.toModel) ∧
        logMaxHeight sys.fri.logBlowup
            (starkShape sys starkModel.extData.d proof.active proof.logDegrees) ≤ 32 ∧
        PinnedTranscript
          (sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N 23) θ B
            (pinPcsBinH sys 25 26 θ))
          m0 pm l
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).1)
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.1)
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk' : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ starkModel sys B false _ _ _ _ 0 hout i hk'
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) false
      starkModel sys (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree starkModel fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep starkModel (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS starkModel.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : (maxLogDegVariant sys B N 23).shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i := by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base sys B hcast _ (hi.le.trans hN.shards) _
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedBinSponge s₀ starkModel sys θ B (maxLogDegVariant sys B N 23) hfixed
      hheightOk hθρ hθ1
      (fun msgs chals => sdoomedPinnedL_pinPcsBin_of_pinPcsBinH sys B N θ hbl hpreH hk msgs chals)
      sdoomedPinnedL_nil hgood hf proof m0 pm [observeNat i]
      (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1 _
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 (hdr := hdr)
      (by rw [hshardIdx]; exact hh)
      (by rw [hshardIdx, pinsOf_pinnedMessage hpinsAll]) hpinsP hactive hstage1 hlogs
      (by
        rw [hdigs, ← hstage1]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), rfl⟩))
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ hz hβ hγ hs' rfl hcheck
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨-, -, msgs, chals, hPm, hml, hcl3, hraw0, hraw1, hcom0, hzf, hβf, hγf⟩ :=
    hone 0 hdr0 proof0 hh0 hproof0
  have htwoPairs : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ 32 := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs⟩ := hparts _ _ _ hh hproof
    obtain ⟨-, htwo, -⟩ := hone _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := starkModel.extData.d) hp).trans htwo
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec) hpre hcov.rows htwoPairs
  rw [hraw1, pinsOf_pinnedMessage hpinsAll] at hpd
  have htake : (chals.take 3).map (·.field) =
      [tFieldAt chals 0, tFieldAt chals 1, tFieldAt chals 2] := by
    match chals, hcl3 with
    | c0 :: c1 :: c2 :: rest, _ => rfl
  rw [htake, hzf, hβf, hγf] at hpd
  have hd : PinnedDoomed starkModel sys (starkModel.baseRows (spongeCommittedRow l)) θ pre
      (batchPinVals starkModel a.pinned)
      [starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).1,
        starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.1,
        starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.2] := by
    refine (pinnedDoomed_congr (fun hdr hh => ?_) (fun root hroot => ?_) _ _).mp hpd
    · refine baseRows_congr starkModel ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩)
    · refine baseRows_congr starkModel ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
  exact fun hviol => hviol (exists_balanced_of_pinnedChecks Fp3Model.two_ne_zero hplain a.pinned hsz
    (fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩)
    hd hmsgs hzero)

/-- **Fixed-trace keyed pinned batch soundness at `v6` (`θ = 553 / 1024`, `L = 7`, `(3 / 4) / 2 ^ 133`),
charging squeeze queries**, for any `sys` (including decoded keys with `sys.maxLogDegree = 30`),
over all batches whose active trace log-degrees are at most `23`. -/
theorem soundness_pinnedFixed_v6_553_133_sq [Fintype D] [Nonempty D] {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hmainW := Admissible.mainWidthOk_sound hmainOk
  have := fp3Model_charP
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < (553 / 1024 : ℝ) := by rw [hbl]; norm_num
  have hθ : (1 : ℝ) < (553 / 1024 : ℝ) * 2 ^ sys.fri.logBlowup := by rw [hbl]; norm_num
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hbl]; norm_num
  have hkeyed := keyedFamily_sdoomedPinnedFamH (fslots := fslots) (slots := slots) (width := width)
    sys (553 / 1024) B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := doomedAll (sdoomedPinnedFamH sys (553 / 1024) B.toBounds N))
      (r := pinnedSpongeMaxSteps B.toBounds 32) (by positivity)
      (hstep_doomedAll hkeyed (by positivity) fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL
          (M := starkModel) (sys := sys.withFixedCommit d)
          (V := maxLogDegVariant (sys.withFixedCommit d) B.toBounds N 23)
          (θ := 553 / 1024) (B := B.toBounds)
          (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
          (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
          (by positivity) (by norm_num) (by norm_num)
          (show (1 / 2 : ℝ) ^ sys.fri.logBlowup < (553 / 1024 : ℝ) ^ 2 by rw [hbl]; norm_num)
          hL7 hfslots
          (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hbl hqn hqpow hfslots hslots hwidth
            hcommit hquery) hlen m hd).mono_right
          (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
            (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
      (queryBound_batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false hadv attempt)
      (queryBoundOn_batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hdeg23, hstmt, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [pinnedFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats starkModel sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats starkModel sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ starkModel sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats starkModel sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hgood' : GoodLogSponge
      (sdoomedPinnedL starkModel sys' (maxLogDegVariant sys' B.toBounds N 23) (553 / 1024)
        B.toBounds (pinPcsBinH sys' 25 26 (553 / 1024))) s₀
      (pinnedSpongeMaxSteps B.toBounds 32) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hj := verifyBatchPinnedPrunedSpongeJ_good_maxLogDeg s₀ sys' (553 / 1024) B.toBounds hbl
    hpreH hk (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    (Fp3Model.natCast_inj_le hNp) hmainW hθρ (by norm_num) hgood' hf pa hcomp hacc hcov hdeg23
  refine hj fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hpairs q hq).2) hbal hkey hstmt
  refine ⟨w, fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩
  · exact Polynomial.natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_accepts hacc hhdr) hθ hp hfix (hpairs q hq).1 i hi

omit [Inhabited D] [DecidableEq D] in
/-- The 133-bit `L = 7` pinning inequalities imply the weaker 128-bit `L = 5` `Admissible.pinningOk`
check (used by `pinnedFixedTranscriptSimulationSq`). -/
theorem pinningOk_5_of_133 (B : BatchBounds) (sys : System Goldilocks D)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order) :
    Admissible.pinningOk Goldilocks.order 3 5 B sys = true := by
  have hpow : 4 * 2 ^ 128 ≤ 4 * 2 ^ 133 := by decide
  simp only [Admissible.pinningOk, Admissible.securityOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hNp⟩
  · exact (Nat.mul_le_mul hpow (Nat.mul_le_mul_right _ (by decide : 5 ≤ 7))).trans hC
  · exact (Nat.mul_le_mul hpow (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (by decide : 5 ≤ 7)) _)).trans hZ
  · exact (Nat.mul_le_mul hpow (Nat.mul_le_mul_right _ (by decide : 5 * (5 - 1) / 2 ≤ 21))).trans hpin
  · exact (Nat.mul_le_mul_right _ hpow).trans hβ
  · exact (Nat.mul_le_mul_right _ hpow).trans hγ

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` at `v6` (`θ = 553 / 1024`, `L = 7`)
for keys generated from fixed traces, over batches with header `logDegrees ≤ 23`**:
raises the classical byte-level RBR term from `(5 M₀ + S · shardQ) / 2 ^ 128` to
**`(5 M₀ + S · shardQ) / 2 ^ 133`** (`> 130.7` bits), working for any `P.bounds.rows` (including
multi-shard batches with `B.rows > 2 ^ 23`) and real decoded wire keys (`sys.maxLogDegree = 30`). -/
theorem verifyBytesPinned_soundness_v6_553_keyed_133_bounded {P : Profile} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (ByteLinkPinnedFixed.keyWith k₀ default).check = true)
    (hks : (ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ByteLink.ComputesByteVerifier (ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteOracle.ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (Wire.encodeKey (ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              (∀ hdr ∈ (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
                ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
              fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hpinOk5 := pinningOk_5_of_133 P.bounds sys hC hZ hβ hγ hpin hNp
  obtain ⟨-, -, -, -, -, hN, -⟩ := Admissible.pinningOk_sound hpinOk5
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationSq (fslots := 32)
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hadm hpinOk5 hmainOk le_rfl le_rfl s₀
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith hw hck
  have hsys := VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := ByteLinkPinnedFixed.queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Wire.PinnedBatch :=
    fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)
  let E : Digest × Wire.PinnedBatch → Prop := fun a =>
    (∀ hdr ∈ a.2.batch.preamble.headers,
      ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧
    ¬ BatchStatementHolds starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l,
      Outcome (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
        attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (Wire.encodeKey (ByteLinkPinnedFixed.keyWith k₀ out.1.1))
          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        (∀ hdr ∈ (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble.headers,
          ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
        ¬ BatchStatementHolds starkModel sys T P.bounds
          (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hdeg23, hbad⟩
    have hroot := ByteLinkPinnedFixed.root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      ByteLinkPinnedFixed.fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hdeg23, ?_, hbad⟩
    · rw [ByteLink.byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, VerifyBytesPinnedKeyed.batchClaims_eq,
        VerifyBytesPinnedKeyed.statementOk_withFixedCommit] at h
      exact h
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false, add_assoc]
    exact add_nonneg
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg zero_le_two _)))
      (ByteLinkHybrid.hybridLoss_nonneg c (NT + N) (NT + Q))
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact ByteLinkHybrid.outcome_bind_pure_fst h₃
  have hmain := ByteLinkHybrid.prob_byteExperiment_le_hybridLoss S hv hfaith
    (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) hadvK attempt E
    (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [ByteLinkPinnedFixed.fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨ByteLinkPinned.batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal := soundness_pinnedFixed_v6_553_133_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hmainOk hkey hT hpreH hk hC hZ hβ hγ hpin hN hNp le_rfl le_rfl hcpow'
    (by rw [hqpow']; norm_num) (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) attempt).bind
      cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) attempt) attempt :=
    VerifyBytesPinnedKeyed.bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hdeg23, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hdeg23, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos zero_lt_two _)]
    linarith

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` at `v6` (`θ = 553 / 1024`, `L = 7`)
for keys generated from fixed traces (`P.bounds.rows ≤ 2 ^ 23`)**:
exact 133-bit counterpart of `VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed`
with the identical forgery event and classical byte-level RBR term
**`(5 M₀ + S · shardQ) / 2 ^ 133`** (`> 130.7` bits). -/
theorem verifyBytesPinned_soundness_v6_553_keyed_133 {P : Profile} {k₀ : Wire.Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (ByteLinkPinnedFixed.keyWith k₀ default).check = true)
    (hks : (ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hrows : P.bounds.rows ≤ 2 ^ 23)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound P.bounds.toBounds * lenBound sys P.bounds.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * P.bounds.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ByteLink.ComputesByteVerifier (ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteOracle.ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (Wire.encodeKey (ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (ByteLink.byteExperiment verifyM (ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
              fun p => (p.1, ByteLinkPinned.pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesPinned_soundness_v6_553_keyed_133_bounded
    hw hck hks hT hma hbl hqn hqpow hcpow hadm hmainOk hkey hstmt hpreH hk
    hC hZ hβ hγ hpin hNp s₀
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith hw hck
  have hsys := VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome ?_).trans (hbound A adv Q hadv output)
  intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
  have hroot := ByteLinkPinnedFixed.root_of_keyedExperiment k₀ sys T hout G hG
  obtain ⟨hchk, -⟩ :=
    ByteLinkPinnedFixed.fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
  simp only [ByteLinkPinnedFixed.fixedCheckOf, Bool.and_eq_true] at hchk
  have hcov := ByteLinkPinned.batchCoveredPinned_of_pinnedBatchCheckOf hchk.2
  have hpreRows : Admissible.preambleRows (fun _ => 1) (sys.withFixedCommit out.1.1)
      (ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble ≤ 2 ^ 23 :=
    hcov.rows.rows.trans hrows
  exact ⟨⟨G, hG, hacc⟩, activeLogDegrees_le_of_preambleRows hpreRows, hbad⟩

end Keyed133

end Cryptix.CertiFRI.P3.GoldilocksExt3
