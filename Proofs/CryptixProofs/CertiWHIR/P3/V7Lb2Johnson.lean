import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti

/-!
# Protocol `v7` `lb = 2` Inner Johnson 128-bit QROM-Q1 Soundness over `GoldilocksExt5` + `Digest64`

Proves the **unconditional** `v7` `lb = 2` (`B = 4`, rate `ρ = 1 / 4`) inner Johnson 128-bit
post-quantum QROM-Q1 theorem over `Fp5Model` (`|Fp5Model| = p ^ 5 ≈ 2 ^ 320`) and `Digest64`
(`|Digest64| = 2 ^ 512`), directly reusing `Cryptix.CertiFRI.P3.GoldilocksExt5.curveListCA_fp5`,
`rbrSound_pcsTensor_johnson_log`, `rbrSound_pcsTensorP_of_nonempty`, `roundErrP_le_261`,
`digest64_sponge_collision_le_quarter_261`, and `Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq`.

## Exact Certified Parameters (`lb = 2`, `qpow = 28`, `ε_rbr ≤ (3 / 4) / 2 ^ 261`)

* Agreement threshold: `θ = 573 / 1024` (`θ² - ρ = 66185 / 1048576 > 0`), Johnson list bound `L = 5`
  (half the `lb = 3` list bound `L = 10`, giving `C(5, 2) = 10` instead of `45`!).
* Minimal query count at `θ = 573 / 1024`: `q ≥ 279` (`573 ^ 279 * 4 * 2 ^ 233 ≤ 3 * 1024 ^ 279`),
  covering `innerLb2JohnsonParams` (`lb = 2, q = 280, qpow = 28`) with headroom!
* Bonus tighter query count bound: `johnson_570_1024_ge_277_pow28_le_three_quarters_261`
  (`θ = 570 / 1024`, `q ≥ 277`, `L = 6`).
* Uniform `curveListCoeff` bound: `curveListCoeff (4 * 2 ^ k) (2 ^ k) ⌈(573 / 1024) * (4 * 2 ^ k)⌉₊
  ≤ 42000000 * 2 ^ k` for every `k : ℕ` (`r ≤ 8`, `L_Y ≤ 17` for all `k ≥ 8`).
* Full Goldilocks domain budget: `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 33` (in particular
  `logMaxHeight ≤ 28`, `sys.maxLogDegree ≤ 26`, full tensor cap `kCol + kOpen ≤ 32`).
* Unconditional QROM-Q1 128-bit PQ theorem: `qrom_soundness_v7_inner_lb2_128`, `_sub_one`, `_decay`,
  plus the explicit `q = 280` corollary `qrom_soundness_v7_inner_lb2_q280_128`.
-/

namespace Cryptix.CertiWHIR.P3.V7Lb2

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5

/-! ## 1. Query Soundness Arithmetic (`lb = 2`, `qpow = 28`, `ε ≤ (3 / 4) / 2 ^ 261`) -/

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
          rw [mul_assoc, ← mul_assoc (4 : ℝ) (3 / 4 : ℝ),
            show (4 : ℝ) * (3 / 4 : ℝ) = 3 by norm_num]
  exact le_of_mul_le_mul_left h1 (by norm_num)

set_option maxRecDepth 4000 in
set_option exponentiation.threshold 512 in
/-- Query soundness for `v7` `lb = 2` (`θ = 573 / 1024`, `q ≥ 279`, `queryPowBits = 28`):
`(573 / 1024) ^ q / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261`. Directly covers `q = 280`! -/
theorem johnson_573_1024_ge_279_pow28_le_three_quarters_261 {q : ℕ} (hq : 279 ≤ q) :
    ((573 / 1024 : ℝ) ^ q) / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hmono : (573 / 1024 : ℝ) ^ q ≤ (573 / 1024 : ℝ) ^ 279 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  -- Prove 573^279 * 4 ≤ 3 * 2^2557 using 279 = 31 * 9.
  have h573 : (573 : ℕ) ^ 279 * 4 ≤ 3 * 2 ^ 2557 := by
    have h31 : (573 : ℕ) ^ 31 * 10000 ≤ 10240 * 2 ^ 284 := by
      have : (2 : ℕ) ^ 284 = (2 ^ 142) ^ 2 := by rw [← pow_mul]
      rw [this]; norm_num
    have hpow := Nat.pow_le_pow_left h31 9
    have hcoeff : (10240 : ℕ) ^ 9 * 4 ≤ 3 * 10000 ^ 9 * 2 := by norm_num
    have hmul : (573 : ℕ) ^ 279 * 10000 ^ 9 * 4 ≤ 3 * 10000 ^ 9 * 2 ^ 2557 := by
      calc (573 : ℕ) ^ 279 * 10000 ^ 9 * 4
          = ((573 ^ 31 * 10000) ^ 9) * 4 := by rw [mul_pow, ← pow_mul]
        _ ≤ ((10240 * 2 ^ 284) ^ 9) * 4 := Nat.mul_le_mul_right 4 hpow
        _ = (10240 ^ 9 * 4) * 2 ^ 2556 := by rw [mul_pow, ← pow_mul, mul_right_comm]
        _ ≤ (3 * 10000 ^ 9 * 2) * 2 ^ 2556 := Nat.mul_le_mul_right _ hcoeff
        _ = 3 * 10000 ^ 9 * 2 ^ 2557 := by rw [mul_assoc, ← pow_succ']
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (10000 : ℕ) ^ 9 by decide)
    calc (10000 : ℕ) ^ 9 * (573 ^ 279 * 4) = 573 ^ 279 * 10000 ^ 9 * 4 := by
          rw [← mul_assoc, mul_comm (10000 ^ 9) (573 ^ 279)]
      _ ≤ 3 * 10000 ^ 9 * 2 ^ 2557 := hmul
      _ = 10000 ^ 9 * (3 * 2 ^ 2557) := by rw [mul_comm 3 (10000 ^ 9), mul_assoc]
  have h279 : ((573 / 1024 : ℝ) ^ 279) / (2 : ℝ) ^ 28 = (573 : ℝ) ^ 279 / (2 : ℝ) ^ 2818 := by
    rw [div_pow, div_div, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
  have h2818 : (2 : ℝ) ^ 2818 = (2 : ℝ) ^ 2557 * (2 : ℝ) ^ 261 := by rw [← pow_add]
  have hbase : ((573 / 1024 : ℝ) ^ 279) / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [h279, h2818]
    exact pow_div_pow2_le_three_quarters_261 h573
  exact (div_le_div_of_nonneg_right hmono (by positivity)).trans hbase

set_option maxRecDepth 4000 in
set_option exponentiation.threshold 512 in
/-- Tighter query soundness for `v7` `lb = 2` (`θ = 570 / 1024`, `q ≥ 277`, `queryPowBits = 28`,
Johnson list bound `L = 6`). -/
theorem johnson_570_1024_ge_277_pow28_le_three_quarters_261 {q : ℕ} (hq : 277 ≤ q) :
    ((570 / 1024 : ℝ) ^ q) / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hmono : (570 / 1024 : ℝ) ^ q ≤ (570 / 1024 : ℝ) ^ 277 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  -- 570^277 * 4 ≤ 3 * 2^2537.
  have h570 : (570 : ℕ) ^ 277 * 4 ≤ 3 * 2 ^ 2537 := by
    have h69 : (570 : ℕ) ^ 69 * 1000 ≤ 803 * 2 ^ 632 := by
      have : (2 : ℕ) ^ 632 = (2 ^ 158) ^ 4 := by rw [← pow_mul]
      rw [this]; norm_num
    have hpow := Nat.pow_le_pow_left h69 4
    have hfin : (803 : ℕ) ^ 4 * 570 * 4 ≤ 3 * 1000 ^ 4 * 2 ^ 9 := by norm_num
    have hmul : (570 : ℕ) ^ 277 * 1000 ^ 4 * 4 ≤ 3 * 1000 ^ 4 * 2 ^ 2537 := by
      calc (570 : ℕ) ^ 277 * 1000 ^ 4 * 4
          = (570 ^ 69 * 1000) ^ 4 * 570 * 4 := by
            rw [mul_pow, ← pow_mul, show (570 : ℕ) ^ 277 = 570 ^ (69 * 4) * 570 by
              rw [← pow_succ]]
            ring
        _ ≤ (803 * 2 ^ 632) ^ 4 * 570 * 4 :=
            Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right 570 hpow)
        _ = (803 ^ 4 * 570 * 4) * 2 ^ 2528 := by
            have hpow2 : (2 ^ 632 : ℕ) ^ 4 = 2 ^ 2528 := by
              rw [← pow_mul, show (632 : ℕ) * 4 = 2528 from rfl]
            rw [mul_pow, hpow2, Nat.mul_right_comm (803 ^ 4), Nat.mul_right_comm (803 ^ 4 * 570)]
        _ ≤ (3 * 1000 ^ 4 * 2 ^ 9) * 2 ^ 2528 := Nat.mul_le_mul_right _ hfin
        _ = 3 * 1000 ^ 4 * 2 ^ 2537 := by rw [mul_assoc, ← pow_add]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (1000 : ℕ) ^ 4 by decide)
    calc (1000 : ℕ) ^ 4 * (570 ^ 277 * 4) = 570 ^ 277 * 1000 ^ 4 * 4 := by
          rw [← mul_assoc, mul_comm (1000 ^ 4) (570 ^ 277)]
      _ ≤ 3 * 1000 ^ 4 * 2 ^ 2537 := hmul
      _ = 1000 ^ 4 * (3 * 2 ^ 2537) := by rw [mul_comm 3 (1000 ^ 4), mul_assoc]
  have h277 : ((570 / 1024 : ℝ) ^ 277) / (2 : ℝ) ^ 28 = (570 : ℝ) ^ 277 / (2 : ℝ) ^ 2798 := by
    rw [div_pow, div_div, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
  have h2798 : (2 : ℝ) ^ 2798 = (2 : ℝ) ^ 2537 * (2 : ℝ) ^ 261 := by rw [← pow_add]
  have hbase : ((570 / 1024 : ℝ) ^ 277) / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [h277, h2798]
    exact pow_div_pow2_le_three_quarters_261 h570
  exact (div_le_div_of_nonneg_right hmono (by positivity)).trans hbase

/-! ## 2. Sharp Uniform `curveListCoeff` Bound for `lb = 2`, `θ = 573 / 1024` -/

/-- Sharp uniform `curveListCoeff` constant for `v7` `lb = 2` (`B = 4`, `θ = 573 / 1024`,
`Rmax = 8`, `Lmax = 17`): `curveListCoeff (4 * 2 ^ k) (2 ^ k) ⌈(573 / 1024) * (4 * 2 ^ k)⌉₊
≤ 42000000 * 2 ^ k` for every `k : ℕ`. -/
private theorem curveListCoeff_573_1024_le (k : ℕ) :
    Cryptix.CertiFRI.CurveListCAProof.curveListCoeff (4 * 2 ^ k) (2 ^ k)
      ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)⌉₊ ≤ 42000000 * 2 ^ k := by
  by_cases hk8 : k < 8
  · interval_cases k
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 0 : ℕ) : ℝ)⌉₊ = 3 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]; unfold Cryptix.CertiFRI.CurveListCAProof.curveListCoeff; norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 1 : ℕ) : ℝ)⌉₊ = 5 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 2 : ℕ) : ℝ)⌉₊ = 9 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 3 : ℕ) : ℝ)⌉₊ = 18 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 4 : ℕ) : ℝ)⌉₊ = 36 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 5 : ℕ) : ℝ)⌉₊ = 72 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 6 : ℕ) : ℝ)⌉₊ = 144 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ 7 : ℕ) : ℝ)⌉₊ = 287 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [Cryptix.CertiFRI.CurveListCAProof.curveListCoeff, Cryptix.CertiFRI.CurveListCAProof.gsDegY,
        Cryptix.CertiFRI.CurveListCAProof.gsDegX, Cryptix.CertiFRI.CurveListCAProof.gsMult]
      norm_num
  · -- For `k ≥ 8`, `1024 ∣ 4 * 2 ^ k`, so the ceiling is exact: `A = 573 * m` with `d = 256 * m`.
    have hk_ge : 8 ≤ k := Nat.le_of_not_lt hk8
    set m : ℕ := 2 ^ (k - 8)
    have hm_pos : 1 ≤ m := Nat.one_le_pow _ 2 two_pos
    have hd_eq : 2 ^ k = 256 * m := by
      dsimp only [m]
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, Nat.add_sub_cancel' hk_ge]
    have hn_eq : 4 * 2 ^ k = 1024 * m := by rw [hd_eq]; ring
    have hA_eq : ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)⌉₊ = 573 * m := by
      have hval : (573 / 1024 : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ) = ((573 * m : ℕ) : ℝ) := by
        rw [hn_eq]; push_cast; ring
      rw [hval, Nat.ceil_natCast]
    rw [hA_eq]
    set d : ℕ := 2 ^ k
    set n : ℕ := 4 * d
    set A : ℕ := 573 * m
    have hd_pos : 0 < d := by rw [hd_eq]; omega
    have hd0 : d ≠ 0 := by omega
    have hd1 : d ≠ 1 := by rw [hd_eq]; omega
    have hden_eq : A ^ 2 - n * (d - 1) = 66185 * m ^ 2 + 1024 * m := by
      have hadd : (66185 * m ^ 2 + 1024 * m) + n * (d - 1) = A ^ 2 := by
        have hsub : n * (d - 1) + n = n * d := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        have hnd : n * d = 262144 * m ^ 2 := by
          rw [hn_eq, hd_eq]; ring
        have hA2 : A ^ 2 = 328329 * m ^ 2 := by dsimp only [A]; ring
        have hn_m : n = 1024 * m := hn_eq
        omega
      exact Nat.sub_eq_of_eq_add hadd.symm
    have hnum_lt : 2 * (d - 1) * n < 8 * (A ^ 2 - n * (d - 1)) := by
      rw [hden_eq]
      have hle : 2 * (d - 1) * n ≤ 2 * d * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (Nat.sub_le d 1))
      have h2dn : 2 * d * n = 524288 * m ^ 2 := by
        rw [hn_eq, hd_eq]; ring
      have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
      nlinarith
    have hr_le : Cryptix.CertiFRI.CurveListCAProof.gsMult n d A ≤ 8 := by
      unfold Cryptix.CertiFRI.CurveListCAProof.gsMult
      have hdiv_lt : 2 * (d - 1) * n / (A ^ 2 - n * (d - 1)) < 8 :=
        Nat.div_lt_of_lt_mul (by rwa [mul_comm 8] at hnum_lt)
      omega
    have hDX_le_m : Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A ≤ 4584 * m - 1 := by
      unfold Cryptix.CertiFRI.CurveListCAProof.gsDegX
      have hm1 : Cryptix.CertiFRI.CurveListCAProof.gsMult n d A * A ≤ 8 * A :=
        Nat.mul_le_mul_right A hr_le
      have h8A : 8 * A = 4584 * m := by dsimp only [A]; ring
      omega
    have hL_le : Cryptix.CertiFRI.CurveListCAProof.gsDegY n d A ≤ 17 := by
      unfold Cryptix.CertiFRI.CurveListCAProof.gsDegY
      rw [ite_eq_right (by omega : ¬ d ≤ 1)]
      have hlt : Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A < (d - 1) * 18 := by
        have h1 : (d - 1) * 18 = 4608 * m - 18 := by
          have : (d - 1) * 18 + 18 = d * 18 := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          rw [hd_eq] at this
          omega
        omega
      have hdiv_lt : Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A / (d - 1) < 18 :=
        Nat.div_lt_of_lt_mul hlt
      omega
    have hDX_le : Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A ≤ 32 * d := by
      have h1 : Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A ≤
          Cryptix.CertiFRI.CurveListCAProof.gsMult n d A * A := Nat.sub_le _ 1
      have hA_le : A ≤ n := by rw [hn_eq]; dsimp only [A]; omega
      calc Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A
          ≤ Cryptix.CertiFRI.CurveListCAProof.gsMult n d A * A := h1
        _ ≤ 8 * n := Nat.mul_le_mul hr_le hA_le
        _ = 32 * d := by dsimp only [n]; ring
    unfold Cryptix.CertiFRI.CurveListCAProof.curveListCoeff
    rw [ite_eq_right hd0, ite_eq_right hd1]
    set r := Cryptix.CertiFRI.CurveListCAProof.gsMult n d A
    set D_X := Cryptix.CertiFRI.CurveListCAProof.gsDegX n d A
    set L_Y := Cryptix.CertiFRI.CurveListCAProof.gsDegY n d A
    set D_Z1 := (r + 1) * L_Y
    have hDZ1_le : D_Z1 ≤ 153 := by
      dsimp only [D_Z1]
      exact Nat.mul_le_mul (Nat.add_le_add_right hr_le 1) hL_le
    have hterm1 : (2 * L_Y + 1) * D_X ≤ 42000000 * d := by
      calc (2 * L_Y + 1) * D_X ≤ (2 * 17 + 1) * (32 * d) := Nat.mul_le_mul (by omega) hDX_le
        _ ≤ 42000000 * d := by omega
    have hB3_le : ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1 ≤
        1917549 * d := by
      have hsq : L_Y ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left hL_le 2
      have hq1 : L_Y ^ 2 + 4 * L_Y + 4 ≤ 361 * d := by
        have : L_Y ^ 2 + 4 * L_Y + 4 ≤ 361 := by omega
        exact this.trans (Nat.le_mul_of_pos_right 361 hd_pos)
      have hq2 : 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ 12172 * d := by
        have hm1 : 2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ 12172 := by
          have : L_Y ^ 2 + 4 * L_Y + 1 ≤ 358 := by omega
          calc 2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ (2 * 17) * 358 :=
                Nat.mul_le_mul (by omega) this
            _ = 12172 := by decide
        calc 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)
            = (2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * d := by ring
          _ ≤ 12172 * d := Nat.mul_le_mul_right d hm1
      calc ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1
          ≤ (361 * d + 12172 * d) * 153 := Nat.mul_le_mul (Nat.add_le_add hq1 hq2) hDZ1_le
        _ = 1917549 * d := by ring
    have hB4_le : (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y) ≤ 1917549 * d := by
      have h1 : (4 * L_Y + 2) * D_Z1 ≤ 10710 * d := by
        have : (4 * L_Y + 2) * D_Z1 ≤ 10710 := by
          calc (4 * L_Y + 2) * D_Z1 ≤ (4 * 17 + 2) * 153 := Nat.mul_le_mul (by omega) hDZ1_le
            _ = 10710 := by decide
        exact this.trans (Nat.le_mul_of_pos_right 10710 hd_pos)
      have h2 : n * (D_Z1 + L_Y) ≤ 680 * d := by
        dsimp only [n]
        calc 4 * d * (D_Z1 + L_Y) = (4 * (D_Z1 + L_Y)) * d := by ring
          _ ≤ 680 * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hterm2 : 2 * D_Z1 + L_Y * max
        (((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
        ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤ 42000000 * d := by
      have h2Z : 2 * D_Z1 ≤ 306 * d :=
        (by omega : 2 * D_Z1 ≤ 306).trans (Nat.le_mul_of_pos_right 306 hd_pos)
      have hmax_le : max
          (((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
          ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤ 1917549 * d :=
        max_le hB3_le hB4_le
      calc 2 * D_Z1 + L_Y * max _ _
          ≤ 306 * d + 17 * (1917549 * d) := Nat.add_le_add h2Z (Nat.mul_le_mul hL_le hmax_le)
        _ ≤ 42000000 * d := by omega
    exact max_le hterm1 hterm2

/-! ## 3. Tier-2 Unconditional `v7` `lb = 2` Inner Johnson Tensor PCS `RbrSound` -/

set_option maxRecDepth 4000 in
/-- **Unconditional `v7` `lb = 2` Inner Johnson `RbrSound` over `GoldilocksExt5`**
(`lb = 2`, `q ≥ 279` covering `q = 280`, `queryPowBits = 28`, `θ = 573 / 1024`,
per-round error `(3 / 4) / 2 ^ 261`): holds across `logMaxHeight ≤ 32`, `kCol + kOpen ≤ 32`,
and `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 33` (in particular all `logMaxHeight ≤ 28`,
`sys.maxLogDegree ≤ 26`, full tensor cap `32`). -/
theorem rbrSound_pcsTensor_johnson_v7_inner_lb2_full (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 279 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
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
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (573 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  intro wf P
  set H := logMaxHeight params.logBlowup shape
  set K := tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)
  set Cd : ℕ := 42000000
  set cT : ℝ := ((Cd : ℝ) / 4) * (2 : ℝ) ^ H
  have hθ0 : (0 : ℝ) < 573 / 1024 := by norm_num
  have hθ1 : (573 / 1024 : ℝ) ≤ 1 := by norm_num
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < (573 / 1024 : ℝ) ^ 2 := by
    rw [hbl]; norm_num
  have hcT0 : 0 ≤ cT := by positivity
  have hT : ∀ (j k : ℕ), j ≤ numRounds params shape → 2 ≤ k →
      (Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (2 ^ (H - j))
        (2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen)
        ⌈(573 / 1024 : ℝ) * (2 : ℝ) ^ (H - j)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * cT := by
    intro j k hj hk2
    set e : ℕ := numRounds params shape - j + params.logFinalPolyLen
    have hH_eq : H = numRounds params shape + 2 + params.logFinalPolyLen := by
      unfold numRounds
      unfold FriParams.logFinalHeight at hheight ⊢
      dsimp only [H] at hheight ⊢
      rw [hbl] at hheight ⊢
      omega
    have hdj_eq : 2 ^ (numRounds params shape - j) * 2 ^ params.logFinalPolyLen = 2 ^ e := by
      dsimp only [e]; rw [pow_add]
    have hnj_eq : 2 ^ (H - j) = 4 * 2 ^ e := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      congr 1; omega
    have hnat1 := Cryptix.CertiFRI.CurveListCAProof.curveListThreshold_le_mul_coeff (4 * 2 ^ e) (2 ^ e)
      ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ e : ℕ) : ℝ)⌉₊ k hk2
    have hnat2 := curveListCoeff_573_1024_le e
    have hnat3 : Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (4 * 2 ^ e) (2 ^ e)
        ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ e : ℕ) : ℝ)⌉₊ k ≤ (k - 1) * (Cd * 2 ^ e) :=
      hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
    have hcast : (Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (4 * 2 ^ e) (2 ^ e)
        ⌈(573 / 1024 : ℝ) * ((4 * 2 ^ e : ℕ) : ℝ)⌉₊ k : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((Cd : ℝ) * ((2 ^ e : ℕ) : ℝ)) := by exact_mod_cast hnat3
    have h4e_le : 4 * 2 ^ e ≤ 2 ^ H := by
      rw [← hnj_eq]; exact Nat.pow_le_pow_right two_pos (Nat.sub_le H j)
    have h4e_r : (4 : ℝ) * ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast h4e_le
    have hCdj : (Cd : ℝ) * ((2 ^ e : ℕ) : ℝ) ≤ cT := by
      dsimp only [cT]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc (Cd : ℝ) * ((2 ^ e : ℕ) : ℝ) * 4 = (Cd : ℝ) * (4 * ((2 ^ e : ℕ) : ℝ)) := by ring
        _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left h4e_r (Nat.cast_nonneg _)
    have hnj_cast : ((4 * 2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (H - j) := by
      rw [← hnj_eq]; push_cast; rfl
    rw [hnj_eq, hdj_eq, ← hnj_cast]
    exact hcast.trans (mul_le_mul_of_nonneg_left hCdj (Nat.cast_nonneg _))
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ : (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ 2) /
      ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2)) * (1 - (573 / 1024 : ℝ)) ≤ 3 := by
    norm_num
  have hLJ' : (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
      ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤ 3 * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 32 := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
        ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1) *
      (2 : ℝ) ^ K ≤ (Goldilocks.order : ℝ) ^ 5 := by
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    have hpowK : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ 32 := by
      exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hsum1 : cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + 4 * 4) / 4) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 4 * 4) / 4 = (Cd : ℝ) / 4 + 3 + 1 := by ring
      have hsumH : cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
            ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1 ≤
          ((Cd : ℝ) / 4 + 3) * (2 : ℝ) ^ H + 1 := by dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / 4 + 3) * (2 : ℝ) ^ H ≤ ((Cd : ℝ) / 4 + 3) * (2 : ℝ) ^ 32 :=
        mul_le_mul_of_nonneg_left h2H (by positivity)
      rw [hdiv]; linarith
    have hprod1 : (cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
        (((Cd : ℝ) + 4 * 4) / 4) * (2 : ℝ) ^ 64 := by
      calc _ ≤ ((((Cd : ℝ) + 4 * 4) / 4) * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 32 :=
            mul_le_mul hsum1 hpowK (by positivity) (by positivity)
        _ = (((Cd : ℝ) + 4 * 4) / 4) * (2 : ℝ) ^ 64 := by ring
    refine hprod1.trans ?_
    dsimp only [Cd]; unfold Goldilocks.order; norm_num
  have hεα : (K : ℝ) *
      (cT + 2 * (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 5 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    have hcomb2 : cT + 2 * (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 24) / 4) * (2 : ℝ) ^ H := by
      have h2LJ : 2 * (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
            ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤ 6 * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      dsimp only [cT]; linarith
    have hHK_r : (K : ℝ) * (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hHK
    have hnum : (K : ℝ) * (cT + 2 * (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H)) ≤
        (((Cd : ℝ) + 24) / 4) * (2 : ℝ) ^ 33 := by
      calc (K : ℝ) * _ ≤ (K : ℝ) * ((((Cd : ℝ) + 24) / 4) * (2 : ℝ) ^ H) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ = (((Cd : ℝ) + 24) / 4) * ((K : ℝ) * (2 : ℝ) ^ H) := by ring
        _ ≤ (((Cd : ℝ) + 24) / 4) * (2 : ℝ) ^ 33 :=
            mul_le_mul_of_nonneg_left hHK_r (by positivity)
    refine (div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_
    rw [div_le_div_iff₀ hord_pos (by positivity),
      show (2 : ℝ) ^ 261 = (2 : ℝ) ^ 131 * (2 : ℝ) ^ 130 by rw [← pow_add]]
    dsimp only [Cd]; unfold Goldilocks.order; norm_num
  have hεβ : (2 * cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 5 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    have hLJ_nn : 0 ≤ (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
        ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) := by
      rw [hbl]; positivity
    have hnum : 2 * cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
          ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤
        ((2 * (Cd : ℝ) + 12) / 4) * (2 : ℝ) ^ 32 := by
      have h1 : 2 * cT + (((573 / 1024 : ℝ) - (1 / 2 : ℝ) ^ params.logBlowup) /
            ((573 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (573 / 1024 : ℝ)) * (2 : ℝ) ^ H) ≤
          ((2 * (Cd : ℝ) + 12) / 4) * (2 : ℝ) ^ H := by dsimp only [cT]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2H (by positivity))
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    refine (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans ?_)
    rw [div_le_div_iff₀ hord_pos (by positivity),
      show (2 : ℝ) ^ 261 = (2 : ℝ) ^ 131 * (2 : ℝ) ^ 130 by rw [← pow_add]]
    dsimp only [Cd]; unfold Goldilocks.order; norm_num
  have hq : (573 / 1024 : ℝ) ^ params.numQueries / 2 ^ params.queryPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hqpow]
    exact johnson_573_1024_ge_279_pow28_le_three_quarters_261 hqn
  exact rbrSound_pcsTensor_johnson_log params shape hmax hheight
    hθ0 hθ1 hgap hcT0 hT hKM hεα hεβ hq

set_option maxRecDepth 4000 in
/-- Specialization for `logMaxHeight ≤ 28` (`logDegree ≤ 26`, traces up to `2^26 = 67,108,864`
rows) and full tensor challenge cap `kCol + kOpen ≤ 32`. -/
theorem rbrSound_pcsTensor_johnson_v7_inner_lb2_h28 (params : FriParams) (shape : ClaimShape)
    (hbl : params.logBlowup = 2) (hqn : 279 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 28)
    (hheight : params.logFinalHeight ≤ logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt5_wellFormed params shape (hmax.trans (by decide))
    let P := modelParams goldilocksExt5_fieldModel params shape wf
    RbrSound (P.rounds + 2)
      (grindDoomed (powBits params shape)
        (PcsRbr.doomedTensor P.ldt P.shift (tensorCoord params shape) (573 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_pcsTensor_johnson_v7_inner_lb2_full params shape hbl hqn hqpow (hmax.trans (by decide))
    hheight hk
    ((Nat.mul_le_mul hk (Nat.pow_le_pow_right two_pos hmax)).trans (by decide))

/-! ## 4. Pinned-Shape Tensor PCS, Round Errors, ROM Soundness & QROM-Q1 128-bit PQ -/

section PinnedLb2

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] in
/-- Pinned-shape tensor PCS `RbrSound` for `v7` `lb = 2` (`q ≥ 279`, `qpow = 28`,
`θ = 573 / 1024`, `sys.maxLogDegree ≤ 26`). -/
theorem rbrSound_pcsTensorP_v7_inner_lb2 (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 279 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 26)
    (v : ShardView Goldilocks GoldilocksExt5 D Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound (hs.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.pshape starkModel sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord starkModel sys hs)
          (573 / 1024) hs.params.queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 261 := by
  refine rbrSound_pcsTensorP_of_nonempty (by positivity) (by norm_num) v hs fun hne => ?_
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 28 := by
    have := hs.height; rw [hbl] at this ⊢; omega
  have hheight : sys.fri.logFinalHeight ≤
      logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) :=
    (hs.final m hm).trans (Cryptix.CertiFRI.Exec.le_logMaxHeight hm)
  exact rbrSound_pcsTensor_johnson_v7_inner_lb2_h28 sys.fri (v.pshape starkModel sys) hbl hqn
    hqpow hmax hheight hs.cap

omit [Inhabited D] [DecidableEq D] in
/-- **`v7` `lb = 2` (`L = 5`, `C(5, 2) = 10`) pinned round error bound**: every round error of
`roundErrP starkModel sys B 5 ((3 / 4) / 2 ^ 261)` is at most `(3 / 4) / 2 ^ 261`. -/
theorem roundErrP_v7_lb2_le_261 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (i : ℕ) :
    roundErrP starkModel sys B 5 ((3 / 4 : ℝ) / 2 ^ 261) i ≤ (3 / 4 : ℝ) / 2 ^ 261 :=
  roundErrP_le_261 sys B 5 hC hZ hβ hγ
    (by rw [show Nat.choose 5 2 = 10 by decide]; exact hpin) i

/-- Transcript-indexed state function of the `v7` `lb = 2` inner pinned batch verifier. -/
def sdoomedPinnedV7Lb2 (sys : System Goldilocks D) (V : Variant Goldilocks GoldilocksExt5 D)
    (B : Bounds) (i : ℕ)
    (t : Transcript (IMsg Goldilocks GoldilocksExt5 D Fp5Model)
      (UTensorChal Fp5Model fslots slots width) i) : Prop :=
  sdoomedPinnedL starkModel sys V (573 / 1024) B
    (pinPcsBin starkModel sys (573 / 1024)) t.msgs (chalsOf t)

theorem sdoomedPinnedV7Lb2_nil (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds) :
    sdoomedPinnedV7Lb2 (fslots := fslots) (slots := slots) (width := width) sys V B 0 .nil :=
  sdoomedPinnedL_nil

/-- **Uniform RBR soundness (`≤ (3 / 4) / 2 ^ 261`) for `v7` `lb = 2` inner pinned batch IOP**
(`lb = 2`, `q ≥ 279`, `qpow = 28`, `θ = 573 / 1024`, `L = 5`, `sys.maxLogDegree ≤ 26`). -/
theorem rbrSound_v7_inner_lb2_261 (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 2) (hqn : 279 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 26)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) :
    RbrSound r
      (sdoomedPinnedV7Lb2 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hstep : PinPcsStep
      (pinPcsBin (fslots := fslots) (slots := slots) (width := width)
        starkModel sys (573 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 261) :=
    pinPcsStep_bin (by positivity) hfslots hslots hwidth hcommit hquery
      (fun v hs => rbrSound_pcsTensorP_v7_inner_lb2 sys hbl hqn hqpow hdeg v hs)
  intro i _ t m hd
  have hlen : (chalsOf t).length = t.msgs.length := by
    rw [length_chalsOfT, Transcript.length_msgs]
  have hfrac := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V)
    (θ := 573 / 1024) (B := B) (L := 5) (by positivity) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (by rw [hbl]; norm_num) hfslots hstep hlen m hd
  exact hfrac.mono_right (roundErrP_v7_lb2_le_261 sys B hC hZ hβ hγ hpin t.msgs.length)

/-- **Classical ROM incremental-sponge pinned batch STARK soundness for `v7` `lb = 2` inner
over `Digest64`**: `≤ N' / 2 ^ 261` for all `6 * N' ≤ 2 ^ 251`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v7_inner_lb2_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 279 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 26)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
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
            BatchViolatesPinnedJ s₀ starkModel sys (573 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 := by
  have hrom := soundness_verifyBatchTensorPinnedPrunedSpongeJ s₀ starkModel sys (573 / 1024) B
    hplain Fp5Model.two_ne_zero hmainW hfixed hheightOk hN (Fp5Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v7_inner_lb2 sys hbl hqn hqpow hdeg v hs)
    (roundErrP_v7_lb2_le_261 sys B hC hZ hβ hγ hpin) (by positivity) hadv attempt
  refine hrom.trans ?_
  have hcol := digest64_sponge_collision_le_quarter_261 hQ
  set M : ℝ := ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ)
  calc M * ((3 / 4 : ℝ) / 2 ^ 261) + 3 * M ^ 2 / (2 * Fintype.card Digest64)
      ≤ M * ((3 / 4 : ℝ) / 2 ^ 261) + M / (4 * 2 ^ 261) := add_le_add le_rfl hcol
    _ = M / 2 ^ 261 := by generalize (2 : ℝ) ^ 261 = T; ring

/-- **Unconditional 128-bit Post-Quantum QROM-Q1 Soundness for Protocol `v7` `lb = 2` Inner**
(`GoldilocksExt5` + `Digest64`, binary pinned batch verifier at `lb = 2`, `q ≥ 279` including
`q = 280`, `queryPowBits = 28`, `θ = 573 / 1024`, `L = 5`, `sys.maxLogDegree ≤ 26`).
Instantiates `Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq` with zero custom axioms and zero
`sorry`s. -/
theorem qrom_soundness_v7_inner_lb2_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 2) (hqn : 279 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 26)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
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
        (sdoomedPinnedV7Lb2 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq
    (rbrSound_v7_inner_lb2_261 sys V_var B r hbl hqn hqpow hdeg hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Strict sub-unit corollary: `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_inner_lb2_128_sub_one
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 2) (hqn : 279 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 26)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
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
        (sdoomedPinnedV7Lb2 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) < 1 :=
  Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_v7_inner_lb2_261 sys V_var B r hbl hqn hqpow hdeg hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Quadratic advantage decay: `measProb Forge ≤ 1 / 2 ^ (2 * s)` for `s ≤ 128`,
`Q + Nv ≤ 2 ^ (128 - s)`. -/
theorem qrom_soundness_v7_inner_lb2_128_decay
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 2) (hqn : 279 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 26)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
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
        (sdoomedPinnedV7Lb2 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s'.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s'.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) :=
  Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq_decay
    (rbrSound_v7_inner_lb2_261 sys V_var B r hbl hqn hqpow hdeg hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-- Locked preset specialization matching `innerLb2JohnsonParams` (`lb = 2, q = 280, qpow = 28`). -/
theorem qrom_soundness_v7_inner_lb2_q280_128
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hbl : sys.fri.logBlowup = 2) (hqn : sys.fri.numQueries = 280)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 26)
    (hC : 4 * 2 ^ 261 * (5 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (10 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 281 ≤ slots)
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
        (sdoomedPinnedV7Lb2 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2) :
    Cryptix.CertiFRI.Qrom.measProb Forge (Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  qrom_soundness_v7_inner_lb2_128 sys V_var B r hbl (by omega) hqpow hdeg hC hZ hβ hγ hpin
    hfslots (by omega) hcommit hquery hwidth decodeChal extractChal hExtract obs hObs hV alg hO
    hN Forge hForge

end PinnedLb2

end Cryptix.CertiWHIR.P3.V7Lb2
