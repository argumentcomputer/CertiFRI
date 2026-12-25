import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch
import CryptixProofs.CertiFRI.Exec.Stark.PcsSoundTensor
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.Qrom.BcsLiftInterface
import CryptixProofs.CertiFRI.Qrom.CompressedOracle

/-!
# Protocol `v7` Inner Pinned-Batch Johnson + 128-bit QROM-Q1 Soundness over `GoldilocksExt5` + `Digest64`

Concrete unconditional formalization of the binary pinned batch verifier
(`verifyBatchTensorPinned`, pruned Merkle paths, incremental sponge) and its direct
128-bit post-quantum QROM-Q1 soundness bridge over the Goldilocks quintic binomial extension
`GoldilocksExt5` (`Fp5Model ≃+* GF(p)[X] / (X^5 - 3)`, `|Fp5Model| = p ^ 5 ≈ 2 ^ 320`) and
64-byte `Digest64` (`BLAKE2b-512`, `|Digest64| = 2 ^ 512`), at Protocol `v7` inner parameters:

* `logBlowup = 3` (`B = 8`, rate `ρ = 1 / 8`), `numQueries ≥ 174`, `queryPowBits = 28`,
  `commitPowBits = 0`, binary folding, agreement threshold `θ = 401 / 1024`, Johnson list
  bound `L = 10`, target uniform RBR per-round error `ε = (3 / 4) / 2 ^ 261`.

## Contents

1. **Unconditional `CurveListCA` over `Fp5Model` (zero extra hypotheses):**
   * `charP_fp5Model : CharP Fp5Model Goldilocks.order`
   * `curveListCA_fp5 : CurveListCA Fp5Model CurveListCAProof.curveListThreshold`
2. **Tier-2 Logarithmic-Scaling Tensor PCS `RbrSound` at `(3 / 4) / 2 ^ 261`:**
   * `johnson_401_1024_ge_174_pow28_le_three_quarters_261`
   * `rbrSound_pcsTensor_johnson_v7_inner_full` (full Goldilocks `logMaxHeight ≤ 32`,
     `kCol + kOpen ≤ 32`, under the exact sharp `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 33`
     budget, and `rbrSound_pcsTensor_johnson_v7_inner_h28` at `logMaxHeight ≤ 28`, `kCol + kOpen ≤ 32`)
3. **Pinned-Shape Tensor PCS `RbrSound`:**
   * `rbrSound_pcsTensorP_of_nonempty`
   * `rbrSound_pcsTensorP_v7_inner`
4. **Pinned State Round Errors:**
   * `roundErrJ_v7_le_261`, `roundErrP_le_261`, `roundErrP_v7_le_261`
5. **Classical ROM Incremental-Sponge Pinned Batch STARK Soundness:**
   * `soundness_verifyBatchPinnedPrunedSpongeJ_v7_inner`
   * `soundness_verifyBatchPinnedPrunedSpongeJ_v7_inner_digest64`
6. **Direct QROM-Q1 128-bit PQ Soundness Bridge:**
   * `sdoomedPinnedV7`, `sdoomedPinnedV7_nil`, `rbrSound_v7_inner_261`
   * `qrom_soundness_v7_inner_128_of_model`, `_sub_one_of_model`, `_decay_of_model`
   * `qrom_soundness_v7_inner_128`, `_sub_one`, `_decay` (unconditional Zhandry compressed-oracle
     QROM-Q1 instantiation via `Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq`)
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt5

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp

/-! ## 1. Unconditional `CurveListCA` over `Fp5Model` -/

section CurveListFp5

/-- `Fp5Model` has prime characteristic `Goldilocks.order = 2^64 - 2^32 + 1`. -/
theorem charP_fp5Model : CharP Fp5Model Goldilocks.order := by
  constructor
  intro n
  have hcast : (n : Fp5Model) = Fp5Model.embedHom (n : GoldilocksField) := by
    rw [map_natCast]
  rw [hcast, show (0 : Fp5Model) = Fp5Model.embedHom 0 from (map_zero _).symm,
    Fp5Model.embedHom_injective.eq_iff, ZMod.natCast_eq_zero_iff]

/-- **Unconditional `CurveListCA` over Goldilocks quintic extension `Fp5Model`!**
Since `gsDegY D.card d A ^ 5 ≤ curveListThreshold D.card d A m < G.card ≤ Fintype.card Fp5Model = p ^ 5`,
we immediately get `gsDegY < p`, discharging `CurveListCAProof.curveListCA_of_char_bound` with
zero extra hypotheses and zero custom axioms. -/
theorem curveListCA_fp5 :
    CurveListCA Fp5Model CurveListCAProof.curveListThreshold := by
  let _ : CharP Fp5Model Goldilocks.order := charP_fp5Model
  refine CurveListCAProof.curveListCA_of_char_bound (p := Goldilocks.order)
    fun D d A m G _ hm hd hGcard => Or.inr ?_
  have h1 : CurveListCAProof.gsDegY D.card d A ^ 5 ≤
      CurveListCAProof.curveListThreshold D.card d A m :=
    CurveListCAProof.gsDegY_pow_five_le_curveListThreshold hm hd
  have h2 : G.card ≤ Goldilocks.order ^ 5 := by
    simpa only [Fp5Model.card_fp5Model] using Finset.card_le_univ G
  have hpow_lt : CurveListCAProof.gsDegY D.card d A ^ 5 < Goldilocks.order ^ 5 :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le hGcard h2)
  by_contra hge
  have hle : Goldilocks.order ≤ CurveListCAProof.gsDegY D.card d A := Nat.le_of_not_lt hge
  exact absurd (Nat.pow_le_pow_left hle 5) (not_le_of_gt hpow_lt)

end CurveListFp5

/-! ## 2. Arithmetic & Tier-2 Tensor PCS `RbrSound` for Protocol `v7` Inner -/

section V7InnerPcs

set_option maxRecDepth 4000 in
private theorem pow_div_pow2_le_three_quarters_261 {a n e : ℕ}
    (ha : a ^ n * 4 ≤ 3 * 2 ^ e) :
    (a : ℝ) ^ n / ((2 : ℝ) ^ e * (2 : ℝ) ^ 261) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have har : (a : ℝ) ^ n * 4 ≤ 3 * (2 : ℝ) ^ e := by exact_mod_cast ha
  have hpose : (0 : ℝ) < (2 : ℝ) ^ e := pow_pos (by norm_num) e
  have hpos261 : (0 : ℝ) < (2 : ℝ) ^ 261 := pow_pos (by norm_num) 261
  rw [div_le_div_iff₀ (mul_pos hpose hpos261) hpos261]
  have hmul : (a : ℝ) ^ n * 4 * (2 : ℝ) ^ 261 ≤ (3 * (2 : ℝ) ^ e) * (2 : ℝ) ^ 261 :=
    mul_le_mul_of_nonneg_right har hpos261.le
  have h1 : (4 : ℝ) * ((a : ℝ) ^ n * (2 : ℝ) ^ 261) ≤
      (4 : ℝ) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ e * (2 : ℝ) ^ 261)) := by
    calc (4 : ℝ) * ((a : ℝ) ^ n * (2 : ℝ) ^ 261)
        = (a : ℝ) ^ n * 4 * (2 : ℝ) ^ 261 := by rw [← mul_assoc, mul_comm (4 : ℝ)]
      _ ≤ (3 * (2 : ℝ) ^ e) * (2 : ℝ) ^ 261 := hmul
      _ = (4 : ℝ) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ e * (2 : ℝ) ^ 261)) := by
          rw [mul_assoc, ← mul_assoc (4 : ℝ) (3 / 4 : ℝ), show (4 : ℝ) * (3 / 4 : ℝ) = 3 by norm_num]
  exact le_of_mul_le_mul_left h1 (by norm_num)

/-- Query soundness arithmetic for Protocol `v7` inner (`lb = 3`, `q ≥ 174`, `queryPowBits = 28`)
at `θ = 401 / 1024`: `(401 / 1024) ^ q / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261` (`263.4` query bits vs
`261.415` target bits). -/
theorem johnson_401_1024_ge_174_pow28_le_three_quarters_261 {q : ℕ} (hq : 174 ≤ q) :
    ((401 / 1024 : ℝ) ^ q) / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hmono : (401 / 1024 : ℝ) ^ q ≤ (401 / 1024 : ℝ) ^ 174 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have h401 : (401 : ℕ) ^ 174 * 4 ≤ 3 * 2 ^ 1507 := by
    have h29 : (401 : ℕ) ^ 29 * 100 ≤ 86 * 2 ^ 251 := by norm_num
    have hpow := Nat.pow_le_pow_left h29 6
    have h86 : (86 : ℕ) ^ 6 * 4 ≤ 3 * 100 ^ 6 * 2 := by norm_num
    have hmul : (401 : ℕ) ^ 174 * 100 ^ 6 * 4 ≤ 3 * 100 ^ 6 * 2 ^ 1507 := by
      calc (401 : ℕ) ^ 174 * 100 ^ 6 * 4
          = ((401 ^ 29 * 100) ^ 6) * 4 := by rw [mul_pow, ← pow_mul]
        _ ≤ ((86 * 2 ^ 251) ^ 6) * 4 := Nat.mul_le_mul_right 4 hpow
        _ = (86 ^ 6 * 4) * 2 ^ 1506 := by rw [mul_pow, ← pow_mul, mul_right_comm]
        _ ≤ (3 * 100 ^ 6 * 2) * 2 ^ 1506 := Nat.mul_le_mul_right _ h86
        _ = 3 * 100 ^ 6 * 2 ^ 1507 := by rw [mul_assoc, ← pow_succ']
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (100 : ℕ) ^ 6 by decide)
    calc (100 : ℕ) ^ 6 * (401 ^ 174 * 4) = 401 ^ 174 * 100 ^ 6 * 4 := by
          rw [← mul_assoc, mul_comm (100 ^ 6) (401 ^ 174)]
      _ ≤ 3 * 100 ^ 6 * 2 ^ 1507 := hmul
      _ = 100 ^ 6 * (3 * 2 ^ 1507) := by rw [mul_comm 3 (100 ^ 6), mul_assoc]
  have h174 : ((401 / 1024 : ℝ) ^ 174) / (2 : ℝ) ^ 28 = (401 : ℝ) ^ 174 / (2 : ℝ) ^ 1768 := by
    rw [div_pow, div_div, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
  have h1768 : (2 : ℝ) ^ 1768 = (2 : ℝ) ^ 1507 * (2 : ℝ) ^ 261 := by rw [← pow_add]
  have hbase : ((401 / 1024 : ℝ) ^ 174) / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [h174, h1768]
    exact pow_div_pow2_le_three_quarters_261 h401
  exact (div_le_div_of_nonneg_right hmono (by positivity)).trans hbase

/-- Sharp uniform `curveListCoeff` constant for Protocol `v7` inner (`B = 8`, `θ = 401 / 1024`,
`Rmax = 9`, `Lmax = 28`): `curveListCoeff (8 * 2 ^ k) (2 ^ k) ⌈(401 / 1024) * (8 * 2 ^ k)⌉₊ ≤
400875440 * 2 ^ k` for every `k : ℕ`. -/
private theorem curveListCoeff_401_1024_le (k : ℕ) :
    CurveListCAProof.curveListCoeff (8 * 2 ^ k) (2 ^ k)
      ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ k : ℕ) : ℝ)⌉₊ ≤ 400875440 * 2 ^ k := by
  by_cases hk7 : k < 7
  · interval_cases k
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 0 : ℕ) : ℝ)⌉₊ = 4 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]; unfold CurveListCAProof.curveListCoeff; norm_num
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 1 : ℕ) : ℝ)⌉₊ = 7 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 2 : ℕ) : ℝ)⌉₊ = 13 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 3 : ℕ) : ℝ)⌉₊ = 26 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 4 : ℕ) : ℝ)⌉₊ = 51 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 5 : ℕ) : ℝ)⌉₊ = 101 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ 6 : ℕ) : ℝ)⌉₊ = 201 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
  · -- For `k ≥ 7`, `1024 ∣ 8 * 2 ^ k`, so the ceiling is exact: `A = 401 * m` with `d = 128 * m`.
    have hk_ge : 7 ≤ k := Nat.le_of_not_lt hk7
    set m : ℕ := 2 ^ (k - 7)
    have hm_pos : 1 ≤ m := Nat.one_le_pow _ 2 two_pos
    have hd_eq : 2 ^ k = 128 * m := by
      dsimp only [m]
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, Nat.add_sub_cancel' hk_ge]
    have hn_eq : 8 * 2 ^ k = 1024 * m := by rw [hd_eq]; ring
    have hA_eq : ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ k : ℕ) : ℝ)⌉₊ = 401 * m := by
      have hval : (401 / 1024 : ℝ) * ((8 * 2 ^ k : ℕ) : ℝ) = ((401 * m : ℕ) : ℝ) := by
        rw [hn_eq]; push_cast; ring
      rw [hval, Nat.ceil_natCast]
    rw [hA_eq]
    set d : ℕ := 2 ^ k
    set n : ℕ := 8 * d
    set A : ℕ := 401 * m
    have hd_pos : 0 < d := by rw [hd_eq]; omega
    have hd0 : d ≠ 0 := by omega
    have hd1 : d ≠ 1 := by rw [hd_eq]; omega
    have hden_eq : A ^ 2 - n * (d - 1) = 29729 * m ^ 2 + 1024 * m := by
      have hadd : (29729 * m ^ 2 + 1024 * m) + n * (d - 1) = A ^ 2 := by
        have hsub : n * (d - 1) + n = n * d := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        have hnd : n * d = 131072 * m ^ 2 := by
          rw [hn_eq, hd_eq]; ring
        have hA2 : A ^ 2 = 160801 * m ^ 2 := by dsimp only [A]; ring
        have hn_m : n = 1024 * m := hn_eq
        omega
      exact Nat.sub_eq_of_eq_add hadd.symm
    have hnum_lt : 2 * (d - 1) * n < 9 * (A ^ 2 - n * (d - 1)) := by
      rw [hden_eq]
      have hle : 2 * (d - 1) * n ≤ 2 * d * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (Nat.sub_le d 1))
      have h2dn : 2 * d * n = 262144 * m ^ 2 := by
        rw [hn_eq, hd_eq]; ring
      have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
      nlinarith
    have hr_le : CurveListCAProof.gsMult n d A ≤ 9 := by
      unfold CurveListCAProof.gsMult
      have hdiv_lt : 2 * (d - 1) * n / (A ^ 2 - n * (d - 1)) < 9 :=
        Nat.div_lt_of_lt_mul (by rwa [mul_comm 9] at hnum_lt)
      omega
    have hDX_le_m : CurveListCAProof.gsDegX n d A ≤ 3609 * m - 1 := by
      unfold CurveListCAProof.gsDegX
      have hm1 : CurveListCAProof.gsMult n d A * A ≤ 9 * A := Nat.mul_le_mul_right A hr_le
      have h9A : 9 * A = 3609 * m := by dsimp only [A]; ring
      omega
    have hL_le : CurveListCAProof.gsDegY n d A ≤ 28 := by
      unfold CurveListCAProof.gsDegY
      rw [ite_eq_right (by omega : ¬ d ≤ 1)]
      have hlt : CurveListCAProof.gsDegX n d A < (d - 1) * 29 := by
        have h1 : (d - 1) * 29 = 3712 * m - 29 := by
          have : (d - 1) * 29 + 29 = d * 29 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          rw [hd_eq] at this
          omega
        omega
      have hdiv_lt : CurveListCAProof.gsDegX n d A / (d - 1) < 29 := Nat.div_lt_of_lt_mul hlt
      omega
    have hDX_le : CurveListCAProof.gsDegX n d A ≤ 72 * d := by
      have h1 : CurveListCAProof.gsDegX n d A ≤ CurveListCAProof.gsMult n d A * A := Nat.sub_le _ 1
      have hA_le : A ≤ n := by rw [hn_eq]; dsimp only [A]; omega
      calc CurveListCAProof.gsDegX n d A ≤ CurveListCAProof.gsMult n d A * A := h1
        _ ≤ 9 * n := Nat.mul_le_mul hr_le hA_le
        _ = 72 * d := by dsimp only [n]; ring
    unfold CurveListCAProof.curveListCoeff
    rw [ite_eq_right hd0, ite_eq_right hd1]
    set r := CurveListCAProof.gsMult n d A
    set D_X := CurveListCAProof.gsDegX n d A
    set L_Y := CurveListCAProof.gsDegY n d A
    set D_Z1 := (r + 1) * L_Y
    have hDZ1_le : D_Z1 ≤ 280 := by
      dsimp only [D_Z1]
      exact Nat.mul_le_mul (Nat.add_le_add_right hr_le 1) hL_le
    have hterm1 : (2 * L_Y + 1) * D_X ≤ 400875440 * d := by
      calc (2 * L_Y + 1) * D_X ≤ (2 * 28 + 1) * (72 * d) := Nat.mul_le_mul (by omega) hDX_le
        _ ≤ 400875440 * d := by omega
    have hB3_le : ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1 ≤
        14316960 * d := by
      have hsq : L_Y ^ 2 ≤ 28 ^ 2 := Nat.pow_le_pow_left hL_le 2
      have hq1 : L_Y ^ 2 + 4 * L_Y + 4 ≤ 900 * d := by
        have : L_Y ^ 2 + 4 * L_Y + 4 ≤ 900 := by omega
        exact this.trans (Nat.le_mul_of_pos_right 900 hd_pos)
      have hq2 : 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ 50232 * d := by
        have hm1 : 2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ 50232 := by
          have : L_Y ^ 2 + 4 * L_Y + 1 ≤ 897 := by omega
          calc 2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ (2 * 28) * 897 :=
                Nat.mul_le_mul (by omega) this
            _ = 50232 := by decide
        calc 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)
            = (2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * d := by ring
          _ ≤ 50232 * d := Nat.mul_le_mul_right d hm1
      calc ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1
          ≤ (900 * d + 50232 * d) * 280 := Nat.mul_le_mul (Nat.add_le_add hq1 hq2) hDZ1_le
        _ = 14316960 * d := by ring
    have hB4_le : (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y) ≤ 14316960 * d := by
      have h1 : (4 * L_Y + 2) * D_Z1 ≤ 31920 * d := by
        have : (4 * L_Y + 2) * D_Z1 ≤ 31920 := by
          calc (4 * L_Y + 2) * D_Z1 ≤ (4 * 28 + 2) * 280 := Nat.mul_le_mul (by omega) hDZ1_le
            _ = 31920 := by decide
        exact this.trans (Nat.le_mul_of_pos_right 31920 hd_pos)
      have h2 : n * (D_Z1 + L_Y) ≤ 2464 * d := by
        dsimp only [n]
        calc 8 * d * (D_Z1 + L_Y) = (8 * (D_Z1 + L_Y)) * d := by ring
          _ ≤ 2464 * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hterm2 : 2 * D_Z1 + L_Y * max
        (((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
        ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤ 400875440 * d := by
      have h2Z : 2 * D_Z1 ≤ 560 * d :=
        (by omega : 2 * D_Z1 ≤ 560).trans (Nat.le_mul_of_pos_right 560 hd_pos)
      have hmax_le : max
          (((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
          ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤ 14316960 * d :=
        max_le hB3_le hB4_le
      calc 2 * D_Z1 + L_Y * max _ _
          ≤ 560 * d + 28 * (14316960 * d) := Nat.add_le_add h2Z (Nat.mul_le_mul hL_le hmax_le)
        _ = 400875440 * d := by ring
    exact max_le hterm1 hterm2

/-- **Tier-2 100% Unconditional Logarithmic-Scaling Johnson `RbrSound` for tensor-batched FRI
over `Fp5Model`**, discharging `BatchedLineListCA` internally from `curveListCA_fp5` (linear
factor `kCol + kOpen`, zero unproven proximity assumptions). -/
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
      (Goldilocks.order : ℝ) ^ 5)
    {εmax : ℝ}
    (hα : ((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        (Goldilocks.order : ℝ) ^ 5 ≤ εmax)
    (hβ : (2 * cT + ((θ - (1 / 2 : ℝ) ^ params.logBlowup) /
            (θ ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - θ) * (2 : ℝ) ^ logMaxHeight params.logBlowup shape)) /
        (Goldilocks.order : ℝ) ^ 5 / 2 ^ params.commitPowBits ≤ εmax)
    (hq : θ ^ params.numQueries / 2 ^ params.queryPowBits ≤ εmax) :
    let wf := goldilocksExt5_wellFormed params shape hmax
    let P := modelParams goldilocksExt5_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) θ P.queries))
      (fun _ => εmax) := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  rw [← hcard] at hKM hα hβ
  exact rbrSound_pcsTensor_johnson_log_of_curveListCA goldilocksExt5_fieldModel params shape
    (goldilocksExt5_wellFormed params shape hmax) curveListCA_fp5
    hheight hθ0 hθ1 hgap hcT0 hT hKM hα hβ hq

/-- **Tier-2 Unconditional Protocol `v7` Inner Johnson `RbrSound` over `GoldilocksExt5`**
(`lb = 3`, `q ≥ 174`, `queryPowBits = 28`, `θ = 401 / 1024`, per-round error `(3 / 4) / 2 ^ 261`):
holds across the full Goldilocks domain range `logMaxHeight ≤ 32` and `kCol + kOpen ≤ 32` under
the exact sharp `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 33` budget (which covers all shapes
with `logMaxHeight ≤ 28`, `kCol + kOpen ≤ 32`, i.e., traces up to `2 ^ 25 = 33,554,432` rows at
full tensor challenge cap `32`, as well as larger domains at proportionally fewer challenges). -/
theorem rbrSound_pcsTensor_johnson_v7_inner_full (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 3) (hqn : 174 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hHK : (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
        2 ^ logMaxHeight params.logBlowup shape ≤ 2 ^ 33) :
    let wf := goldilocksExt5_wellFormed params shape hmax
    let P := modelParams goldilocksExt5_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (401 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  intro wf P
  set H := logMaxHeight params.logBlowup shape
  set K := tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)
  set Cd : ℕ := 400875440
  set cT : ℝ := ((Cd : ℝ) / 8) * (2 : ℝ) ^ H
  have hθ0 : (0 : ℝ) < 401 / 1024 := by norm_num
  have hθ1 : (401 / 1024 : ℝ) ≤ 1 := by norm_num
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < (401 / 1024 : ℝ) ^ 2 := by
    rw [hbl]; norm_num
  have hcT0 : 0 ≤ cT := by positivity
  have hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (CurveListCAProof.curveListThreshold (2 ^ (H - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈(401 / 1024 : ℝ) * (2 : ℝ) ^ (H - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * cT := by
    intro j k hj hk2
    set e : ℕ := numRounds params shape - j + params.logFinalPolyLen
    have hH_eq : H = numRounds params shape + 3 + params.logFinalPolyLen := by
      unfold numRounds
      unfold FriParams.logFinalHeight at hheight ⊢
      dsimp only [H] at hheight ⊢
      rw [hbl] at hheight ⊢
      omega
    have hdj_eq : 2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen = 2 ^ e := by
      dsimp only [e]; rw [pow_add]
    have hnj_eq : 2 ^ (H - j) = 8 * 2 ^ e := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      congr 1; omega
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff (8 * 2 ^ e) (2 ^ e)
      ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ e : ℕ) : ℝ)⌉₊ k hk2
    have hnat2 := curveListCoeff_401_1024_le e
    have hnat3 : CurveListCAProof.curveListThreshold (8 * 2 ^ e) (2 ^ e)
        ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ e : ℕ) : ℝ)⌉₊ k ≤ (k - 1) * (Cd * 2 ^ e) :=
      hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
    have hcast : (CurveListCAProof.curveListThreshold (8 * 2 ^ e) (2 ^ e)
        ⌈(401 / 1024 : ℝ) * ((8 * 2 ^ e : ℕ) : ℝ)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((Cd : ℝ) * ((2 ^ e : ℕ) : ℝ)) := by exact_mod_cast hnat3
    have h8e_le : 8 * 2 ^ e ≤ 2 ^ H := by
      rw [← hnj_eq]; exact Nat.pow_le_pow_right two_pos (Nat.sub_le H j)
    have h8e_r : (8 : ℝ) * ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast h8e_le
    have hCdj : (Cd : ℝ) * ((2 ^ e : ℕ) : ℝ) ≤ cT := by
      dsimp only [cT]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      calc (Cd : ℝ) * ((2 ^ e : ℕ) : ℝ) * 8 = (Cd : ℝ) * (8 * ((2 ^ e : ℕ) : ℝ)) := by ring
        _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left h8e_r (Nat.cast_nonneg _)
    have hnj_cast : ((8 * 2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (H - j) := by
      rw [← hnj_eq]; push_cast; rfl
    rw [hnj_eq, hdj_eq, ← hnj_cast]
    exact hcast.trans (mul_le_mul_of_nonneg_left hCdj (Nat.cast_nonneg _))
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ : (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ 3) /
      ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 3)) * (1 - (401 / 1024 : ℝ)) ≤ 6 := by
    norm_num
  have hLJ' : (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
      ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤ 6 * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 32 := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
        ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1) *
      (2 : ℝ) ^ K ≤ (Goldilocks.order : ℝ) ^ 5 := by
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    have hpowK : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ 32 := by
      exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hsum1 : cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 8 * 7) / 8 = (Cd : ℝ) / 8 + 6 + 1 := by ring
      have hsumH : cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
            ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1 ≤
          ((Cd : ℝ) / 8 + 6) * (2 : ℝ) ^ H + 1 := by dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / 8 + 6) * (2 : ℝ) ^ H ≤ ((Cd : ℝ) / 8 + 6) * (2 : ℝ) ^ 32 :=
        mul_le_mul_of_nonneg_left h2H (by positivity)
      rw [hdiv]; linarith
    have hprod1 : (cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
        (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 64 := by
      calc _ ≤ ((((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 32 :=
            mul_le_mul hsum1 hpowK (by positivity) (by positivity)
        _ = (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 64 := by ring
    refine hprod1.trans ?_
    dsimp only [Cd]; unfold Goldilocks.order; norm_num
  have hεα : (K : ℝ) *
      (cT + 2 * (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 5 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    have hcomb2 : cT + 2 * (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ H := by
      have h2LJ : 2 * (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
            ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤ 12 * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      dsimp only [cT]; linarith
    have hHK_r : (K : ℝ) * (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hHK
    have hnum : (K : ℝ) * (cT + 2 * (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H)) ≤
        (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ 33 := by
      calc (K : ℝ) * _ ≤ (K : ℝ) * ((((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ H) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ = (((Cd : ℝ) + 96) / 8) * ((K : ℝ) * (2 : ℝ) ^ H) := by ring
        _ ≤ (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ 33 :=
            mul_le_mul_of_nonneg_left hHK_r (by positivity)
    refine (div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_
    rw [div_le_div_iff₀ hord_pos (by positivity),
      show (2 : ℝ) ^ 261 = (2 : ℝ) ^ 131 * (2 : ℝ) ^ 130 by rw [← pow_add]]
    dsimp only [Cd]; unfold Goldilocks.order; norm_num
  have hεβ : (2 * cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 5 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    have hLJ_nn : 0 ≤ (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
        ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) := by
      rw [hbl]; positivity
    have hnum : 2 * cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤
        ((2 * (Cd : ℝ) + 48) / 8) * (2 : ℝ) ^ 32 := by
      have h1 : 2 * cT + (((401 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
            ((401 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (401 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤
          ((2 * (Cd : ℝ) + 48) / 8) * (2 : ℝ) ^ H := by dsimp only [cT]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2H (by positivity))
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    refine (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_)
    rw [div_le_div_iff₀ hord_pos (by positivity),
      show (2 : ℝ) ^ 261 = (2 : ℝ) ^ 131 * (2 : ℝ) ^ 130 by rw [← pow_add]]
    dsimp only [Cd]; unfold Goldilocks.order; norm_num
  have hq : (401 / 1024 : ℝ) ^ params.numQueries / 2 ^ params.queryPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hqpow]
    exact johnson_401_1024_ge_174_pow28_le_three_quarters_261 hqn
  exact rbrSound_pcsTensor_johnson_log params shape hmax hheight
    hθ0 hθ1 hgap hcT0 hT hKM hεα hεβ hq

/-- Convenience specialization of `rbrSound_pcsTensor_johnson_v7_inner_full` for any shape with
`logMaxHeight ≤ 28` (`logDegree ≤ 25`, traces up to `33,554,432` rows) and full tensor challenge
cap `kCol + kOpen ≤ 32`. -/
theorem rbrSound_pcsTensor_johnson_v7_inner_h28 (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 3) (hqn : 174 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 28)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt5_wellFormed params shape (hmax.trans (by decide))
    let P := modelParams goldilocksExt5_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (401 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_pcsTensor_johnson_v7_inner_full params shape hbl hqn hqpow (hmax.trans (by decide))
    hheight hk
    ((Nat.mul_le_mul hk (Nat.pow_le_pow_right two_pos hmax)).trans (by decide))

end V7InnerPcs

/-! ## 3. Pinned-Shape Tensor PCS `RbrSound` -/

section PinnedPcs

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **Reduction to non-empty shapes under pinning.** A tensor PCS `RbrSound` bound for shards of
the pinned verifier needs only be proved for shards with at least one committed matrix: with no
committed matrix, the opening protocol has no claim and is never doomed. -/
theorem rbrSound_pcsTensorP_of_nonempty {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] [DecidableEq K] [Fintype K] {M : StarkModel F EF K}
    {sys : System F D} {θ : ℝ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ1 : θ ≤ 1)
    (v : ShardView F EF D K) (hs : SupportedP M sys v)
    (h : (v.pshape M sys).flatten ≠ [] →
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs) :
    RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape M sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
          hs.params.queries))
      fun _ => εpcs := by
  by_cases hne : (v.pshape M sys).flatten = []
  swap
  · exact h hne
  have hnil : claimRefs sys.fri.logBlowup (v.pshape M sys) = [] := by
    have hlen_p : (pointRefs sys.fri.logBlowup (v.pshape M sys)).length = 0 := by
      rw [length_pointRefs_eq, hne]; rfl
    have hpnil : pointRefs sys.fri.logBlowup (v.pshape M sys) = [] :=
      List.eq_nil_of_length_eq_zero hlen_p
    simp [claimRefs, hpnil]
  have hzero : ∀ j, hs.params.numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.pshape M sys) _ j).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensor_of_not_claimsFail ?_
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1,
    fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

omit [Inhabited D] [DecidableEq D] in
/-- **The tensor PCS bound at the pinned shape for every shard of a Protocol `v7` inner system
accepted by the pinned verifier (`lb = 3`, `q ≥ 174`, `queryPowBits = 28`, `θ = 401 / 1024`,
`sys.maxLogDegree ≤ 25`)**: per-round error is literally `(3 / 4) / 2 ^ 261`, unconditionally. -/
theorem rbrSound_pcsTensorP_v7_inner (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 3)
    (hqn : 174 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 25)
    (v : ShardView Goldilocks GoldilocksExt5 D Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs)
          (401 / 1024) hs.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 261 := by
  refine rbrSound_pcsTensorP_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 28 := by
    have := hs.height; rw [hbl] at this ⊢; omega
  have hheight : sys.fri.logFinalHeight ≤
      logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) :=
    (hs.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensor_johnson_v7_inner_h28 sys.fri (v.pshape starkModel sys) hbl hqn
    hqpow hmax hheight hs.cap

end PinnedPcs

/-! ## 4. Pinned State Round Errors (`≤ (3 / 4) / 2 ^ 261`) -/

section PinnedErr

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
private theorem div_card_le_261 {n : ℕ}
    (hn : 4 * 2 ^ 261 * n ≤ 3 * Goldilocks.order ^ 5) :
    (n : ℝ) / Fintype.card Fp5Model ≤ (3 / 4 : ℝ) / 2 ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  rw [hcard, div_le_div_iff₀ hP hT]
  have h : ((4 * 2 ^ 261 * n : ℕ) : ℝ) ≤ ((3 * Goldilocks.order ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast hn
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  generalize (2 : ℝ) ^ 261 = T at h ⊢
  linarith

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- Every Johnson-regime shard round error over `GoldilocksExt5` is at most `(3 / 4) / 2 ^ 261`,
under the exact integer hypotheses on `L * (constraintBound sys 5 - 1)` and
`L * zetaBound sys + cosetBound sys`. -/
theorem roundErrJ_v7_le_261 (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ 261 * (L * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (i : ℕ) :
    roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 261) i ≤ (3 / 4 : ℝ) / 2 ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 261 * (L * (constraintBound sys 5 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 5 : ℕ) : ℝ) := by exact_mod_cast hC
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    generalize (2 : ℝ) ^ 261 = T at h ⊢
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 261 * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 5 : ℕ) : ℝ) := by exact_mod_cast hZ
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h
    generalize (2 : ℝ) ^ 261 = T at h ⊢
    linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
/-- **The round errors of the pinned state function over `GoldilocksExt5` (general `L`).**
Every round error `roundErrP` is at most `(3 / 4) / 2 ^ 261` under the 5 exact integer bounds
against `3 * Goldilocks.order ^ 5`. -/
theorem roundErrP_le_261 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hC : 4 * 2 ^ 261 * (L * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (L.choose 2 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (i : ℕ) :
    roundErrP starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 261) i ≤ (3 / 4 : ℝ) / 2 ^ 261 := by
  have hJ0 : ∀ j < 2, roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 261) j = 0 := fun j hj => by
    unfold roundErrJ; exact ite_eq_left hj
  unfold roundErrP pinPrefixErr
  split_ifs with h0 h1 h2
  · subst h0
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_261 hpin
  · subst h1
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_261 hβ
  · subst h2
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_le_261 hγ
  · rw [zero_add]
    exact roundErrJ_v7_le_261 sys L hC hZ (i - 1)

omit [Inhabited D] [DecidableEq D] in
/-- **Protocol `v7` inner (`L = 10`, `C(10, 2) = 45`) pinned round error bound**: every round
error of `roundErrP starkModel sys B 10 ((3 / 4) / 2 ^ 261)` is at most `(3 / 4) / 2 ^ 261`. -/
theorem roundErrP_v7_le_261 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (i : ℕ) :
    roundErrP starkModel sys B 10 ((3 / 4 : ℝ) / 2 ^ 261) i ≤ (3 / 4 : ℝ) / 2 ^ 261 :=
  roundErrP_le_261 sys B 10 hC hZ hβ hγ
    (by rw [show Nat.choose 10 2 = 45 by decide]; exact hpin) i

end PinnedErr

/-! ## 5. Classical ROM Incremental-Sponge Pinned Batch STARK Soundness -/

section PinnedStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

set_option maxRecDepth 4000 in
/-- For 64-byte `Digest64` (`|Digest64| = 2 ^ 512`), whenever `6 * N ≤ 2 ^ 251` (in particular
for every 128-bit budget `N ≤ 2 ^ 128`), the classical incremental-sponge collision term is at
most `N / (4 * 2 ^ 261)`. -/
theorem digest64_sponge_collision_le_quarter_261 {N : ℕ} (hN : 6 * N ≤ 2 ^ 251) :
    3 * (N : ℝ) ^ 2 / (2 * Fintype.card Digest64) ≤ (N : ℝ) / (4 * 2 ^ 261) := by
  rw [card_digest64, Nat.cast_pow, Nat.cast_ofNat]
  have hNr : 6 * (N : ℝ) ≤ (2 : ℝ) ^ 251 := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h512 : (2 : ℝ) ^ 512 = (2 : ℝ) ^ 251 * (2 : ℝ) ^ 261 := by rw [← pow_add]
  rw [div_le_div_iff₀ (by positivity) (by positivity), h512]
  have h261 : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hmul : 12 * (N : ℝ) ^ 2 ≤ (N : ℝ) * (2 * (2 : ℝ) ^ 251) := by nlinarith
  generalize (2 : ℝ) ^ 261 = T at h261 ⊢
  calc 3 * (N : ℝ) ^ 2 * (4 * T)
      = (12 * (N : ℝ) ^ 2) * T := by ring
    _ ≤ ((N : ℝ) * (2 * (2 : ℝ) ^ 251)) * T :=
        mul_le_mul_of_nonneg_right hmul h261.le
    _ = (N : ℝ) * (2 * ((2 : ℝ) ^ 251 * T)) := by ring

/-- **Classical ROM incremental-sponge pinned batch STARK soundness for Protocol `v7` inner**
(`lb = 3`, `q ≥ 174`, `queryPowBits = 28`, `θ = 401 / 1024`, `L = 10`, `sys.maxLogDegree ≤ 25`)
over `GoldilocksExt5` and any digest `D`, with per-query error `(3 / 4) / 2 ^ 261`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v7_inner (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt5 D Fp5Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt5 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt5 D Fp5Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (401 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 261) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPinnedPrunedSpongeJ s₀ starkModel sys (401 / 1024) B hplain
    Fp5Model.two_ne_zero hmainW hfixed hheightOk hN (Fp5Model.natCast_inj_le hNp) (by norm_num)
    (by norm_num) (by rw [hbl]; norm_num) (L := 10) (by rw [hbl]; norm_num) (by positivity)
    hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v7_inner sys hbl hqn hqpow hdeg v hs)
    (roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin) (by positivity) hadv attempt

/-- **Classical ROM incremental-sponge pinned batch STARK soundness for Protocol `v7` inner with
64-byte `Digest64` (`BLAKE2b-512`), literal bound**: `≤ N' / 2 ^ 261` for all `6 * N' ≤ 2 ^ 251`
(covering every 128-bit query budget `N' ≤ 2 ^ 128`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v7_inner_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 251)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt5 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (401 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 := by
  refine (soundness_verifyBatchPinnedPrunedSpongeJ_v7_inner B s₀ sys hbl hqn hqpow hdeg hplain
    hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth hadv
    attempt).trans ?_
  have hcol := digest64_sponge_collision_le_quarter_261 hQ
  set M : ℝ := ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ)
  calc M * ((3 / 4 : ℝ) / 2 ^ 261) +
        3 * M ^ 2 / (2 * Fintype.card Digest64)
      ≤ M * ((3 / 4 : ℝ) / 2 ^ 261) + M / (4 * 2 ^ 261) := add_le_add le_rfl hcol
    _ = M / 2 ^ 261 := by generalize (2 : ℝ) ^ 261 = T; ring

end PinnedStark

/-! ## 6. Direct QROM-Q1 128-bit PQ Soundness Bridge -/

section QromBridge

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

/-- **Transcript-indexed state function of the Protocol `v7` inner pinned batch verifier**
(`GoldilocksExt5`, binary folding, `θ = 401 / 1024`), lifting `sdoomedPinnedL` directly to
`Cryptix.CertiFRI.Oracle.Transcript (IMsg Goldilocks GoldilocksExt5 D Fp5Model)
(UTensorChal Fp5Model fslots slots width) i`. -/
def sdoomedPinnedV7 (sys : System Goldilocks D) (V : Variant Goldilocks GoldilocksExt5 D)
    (B : Bounds) (i : ℕ)
    (t : Transcript (IMsg Goldilocks GoldilocksExt5 D Fp5Model)
      (UTensorChal Fp5Model fslots slots width) i) : Prop :=
  sdoomedPinnedL starkModel sys V (401 / 1024) B
    (pinPcsBin starkModel sys (401 / 1024)) t.msgs (chalsOf t)

/-- The empty Protocol `v7` inner pinned transcript is doomed. -/
theorem sdoomedPinnedV7_nil (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds) :
    sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V B 0 .nil :=
  sdoomedPinnedL_nil

/-- **Uniform Round-by-Round Soundness (`≤ (3 / 4) / 2 ^ 261`) for the Protocol `v7` inner
pinned batch IOP over `GoldilocksExt5`** (`lb = 3`, `q ≥ 174`, `queryPowBits = 28`,
`θ = 401 / 1024`, `L = 10`, `sys.maxLogDegree ≤ 25`): combines `rbrSound_pcsTensorP_v7_inner`
and `roundErrP_v7_le_261` into an unconditional `Cryptix.CertiFRI.Oracle.RbrSound` certificate. -/
theorem rbrSound_v7_inner_261 (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) :
    RbrSound r
      (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hstep : PinPcsStep
      (pinPcsBin (fslots := fslots) (slots := slots) (width := width)
        starkModel sys (401 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 261) :=
    pinPcsStep_bin (by positivity) hfslots hslots hwidth hcommit hquery
      (fun v hs => rbrSound_pcsTensorP_v7_inner sys hbl hqn hqpow hdeg v hs)
  intro i _ t m hd
  have hlen : (chalsOf t).length = t.msgs.length := by
    rw [length_chalsOfT, Transcript.length_msgs]
  have hfrac := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V)
    (θ := 401 / 1024) (B := B) (L := 10) (by positivity) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (by rw [hbl]; norm_num) hfslots hstep hlen m hd
  exact hfrac.mono_right (roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin t.msgs.length)

/-! ### Tier-1 Parametric CMS19 QROM-Q1 Instantiation (`QromBcsLiftingModel Digest64`) -/

/-- **Tier-1 Parametric QROM-Q1 128-bit PQ Soundness for Protocol `v7` inner**: for any
CMS19-bounded `QromBcsLiftingModel Digest64` whose per-round error is bounded by the verified
Protocol `v7` inner round error `roundErrP starkModel sys B 10 ((3 / 4) / 2 ^ 261) i`
(in particular `m.ε_rbr ≤ (3 / 4) / 2 ^ 261`), the QROM forgery probability for any
`Q + Nv ≤ 2 ^ 128` is at most `((Q + Nv : ℝ) / 2 ^ 128) ^ 2`. -/
theorem qrom_soundness_v7_inner_128_of_model (sys : System Goldilocks Digest64) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C1)
    (hC2_le : m.C2 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP starkModel sys B 10 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 :=
  Cryptix.CertiFRI.Qrom.qrom_bcs_soundness_of_model m hC1_le hC2_le
    (hε.trans (roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin i)) hN

/-- Tier-1 Parametric QROM-Q1 sub-unit corollary: `m.forgeProb < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_inner_128_sub_one_of_model (sys : System Goldilocks Digest64) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C1)
    (hC2_le : m.C2 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP starkModel sys B 10 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb < 1 :=
  Cryptix.CertiFRI.Qrom.qrom_bcs_sub_one_of_model m hC1_le hC2_le
    (hε.trans (roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin i)) hN

/-- Tier-1 Parametric QROM-Q1 quadratic advantage decay: `m.forgeProb ≤ 1 / 2 ^ (2 * s)` for all
`s ≤ 128` and `Q + Nv ≤ 2 ^ (128 - s)`. -/
theorem qrom_soundness_v7_inner_128_decay_of_model (sys : System Goldilocks Digest64) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C1)
    (hC2_le : m.C2 ≤ Cryptix.CertiFRI.Qrom.cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP starkModel sys B 10 ((3 / 4 : ℝ) / 2 ^ 261) i)
    {s : ℕ} (hs : s ≤ 128) (hN : m.Q + m.Nv ≤ 2 ^ (128 - s)) :
    m.forgeProb ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  Cryptix.CertiFRI.Qrom.qrom_bcs_advantage_decay_of_model m hC1_le hC2_le
    (hε.trans (roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin i)) hs hN

/-! ### Tier-2 Unconditional Zhandry Compressed-Oracle 128-bit PQ Soundness -/

/-- **Unconditional 128-bit Post-Quantum QROM-Q1 Soundness for Protocol `v7` Inner**
(`GoldilocksExt5` + `Digest64`, binary pinned batch verifier at `lb = 3`, `q ≥ 174`,
`queryPowBits = 28`, `θ = 401 / 1024`, `L = 10`, `sys.maxLogDegree ≤ 25`):
instantiates `Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq` directly with `rbrSound_v7_inner_261`,
proving unconditionally (zero custom axioms, zero `sorry`s) that for any `Q + Nv ≤ 2 ^ 128`,
the Zhandry compressed-oracle forgery probability is at most `((Q + Nv : ℝ) / 2 ^ 128) ^ 2`. -/
theorem qrom_soundness_v7_inner_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W}
    (hV : ∀ x u, Cryptix.CertiFRI.Qrom.IsUnitary (V x u))
    (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      Cryptix.CertiFRI.Qrom.DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq
    (rbrSound_v7_inner_261 sys V_var B r hbl hqn hqpow hdeg hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Unconditional sub-unit corollary at `Q + Nv ≤ 2 ^ 128`**: `measProb Forge < 1`. -/
theorem qrom_soundness_v7_inner_128_sub_one
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W}
    (hV : ∀ x u, Cryptix.CertiFRI.Qrom.IsUnitary (V x u))
    (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      Cryptix.CertiFRI.Qrom.DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) < 1 :=
  Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_v7_inner_261 sys V_var B r hbl hqn hqpow hdeg hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Unconditional quadratic advantage decay for Protocol `v7` inner**: for any `s ≤ 128` and
`Q + Nv ≤ 2 ^ (128 - s)`, `measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_soundness_v7_inner_128_decay
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W}
    (hV : ∀ x u, Cryptix.CertiFRI.Qrom.IsUnitary (V x u))
    (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      Cryptix.CertiFRI.Qrom.DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s'.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s'.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) :=
  Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq_decay
    (rbrSound_v7_inner_261 sys V_var B r hbl hqn hqpow hdeg hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

end QromBridge

end Cryptix.CertiFRI.P3.GoldilocksExt5
