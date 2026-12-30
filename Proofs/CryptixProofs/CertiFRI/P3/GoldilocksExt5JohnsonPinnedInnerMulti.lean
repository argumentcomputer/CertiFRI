import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti

/-!
# Protocol `v7` Multi-Arity Inner & Endpoint-1 (`mla ∈ {3, 4}, lfp = 8`) Johnson + 128-Bit QROM-Q1 Soundness

Concrete unconditional instantiation of the variable-arity Stage-1-pinned batch STARK verifier
(`verifyBatchTensorMultiArityPinned`, `Exec/Stark/SoundnessPinnedBatch.lean`) over
`GoldilocksExt5` (`Fp5Model`, `|Fp5Model| = Goldilocks.order ^ 5 ≈ 2 ^ 320`) and
`Digest64` (`|Digest64| = 2 ^ 512`), with per-round RBR error `(3 / 4) / 2 ^ 261`,
covering all contractive Pure `v7` (`CDHZ25`) multi-arity FRI parameter families:

1. **Inner `lb = 3` (`v7InnerLb3MultiFriParams mla`, `mla ∈ {3, 4}`, `lfp = 8`, `q ≥ 187`,
   `cpow = 0`, `qpow = 28`)**:
   * Agreement threshold `θ = 401 / 1024`, Johnson list bound `L = 10` (`C(10, 2) = 45`),
     exact Guruswami–Sudan bounds `Rmax = 9`, `Lmax = 28`, uniform coefficient `Cd = 400875440`.
   * Holds polymorphically for every `sys.fri` with `logBlowup = 3`, `174 ≤ numQueries`
     (in particular `187 ≤ numQueries`, plus the `4,096`-shard union bound
     `4096 * (401 / 1024) ^ q / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261`), `queryPowBits = 28`, and
     `0 < maxLogArity` (covering 8-ary `mla = 3`, 16-ary `mla = 4`, and any valid per-round
     folding schedule `arities`).
   * `rbrSound_pcsTensorMulti_v7_inner_lb3_of_budget` (`H ≤ 32`, `K ≤ 32`, `K * 2 ^ H ≤ 2 ^ 33`),
     `rbrSound_pcsTensorMulti_v7_inner_lb3_full` (`H ≤ 28`, `K ≤ 32`), and
     `rbrSound_pcsTensorPMulti_v7_inner_lb3` (`sys.maxLogDegree ≤ 25`, up to `2 ^ 25 ≈ 33.5M`
     trace rows per shard).
   * Full pinned batch IOP `rbrSound_sdoomedPinnedMulti_v7_inner_lb3` and unconditional
     Zhandry compressed-oracle QROM-Q1 128-bit PQ soundness `qrom_soundness_v7_inner_lb3_multi_128`
     (`_sub_one`, `_decay`), plus preset specializations for `v7InnerLb3MultiFriParams mla`.

2. **Inner `lb = 4` (`v7InnerLb4MultiFriParams mla`, `mla ∈ {3, 4}`, `lfp = 8`, `q ≥ 142`,
   `cpow = 0`, `qpow = 28`) & Endpoint 1 (`v7Ep1Q136MultiFriParams`, `mla = 3`, `lfp = 8`,
   `q = 136`, `cpow = 0`, `qpow = 28`)**:
   * Agreement threshold `θ = 287 / 1024`, Johnson list bound `L = 14` (`C(14, 2) = 91`),
     sharpened `d ≥ 256` (`8 ≤ logFinalPolyLen`) Guruswami–Sudan bounds `Rmax = 8`, `Lmax = 36`,
     `Cd = curveListRatioBound 16 8 36 = 1227006792`.
   * Holds polymorphically for every `sys.fri` with `logBlowup = 4`, `8 ≤ logFinalPolyLen`,
     `130 ≤ numQueries` (covering `q = 136` and `q ≥ 142`, plus the `4,096`-shard union bound
     `4096 * (287 / 1024) ^ q / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261`), `queryPowBits = 28`, and
     `0 < maxLogArity`.
   * `rbrSound_pcsTensorMulti_v7_lb4_of_budget` (`H ≤ 32`, `K ≤ 32`, `K * 2 ^ H ≤ 2 ^ 32`),
     `rbrSound_pcsTensorMulti_v7_lb4_full` (`H ≤ 27`, `K ≤ 32`),
     `rbrSound_pcsTensorPMulti_v7_inner_lb4` (`sys.maxLogDegree ≤ 23`), and
     `rbrSound_pcsTensorPMulti_v7_ep1_q136`.
   * Full pinned batch IOP `rbrSound_sdoomedPinnedMulti_v7_inner_lb4` &
     `rbrSound_sdoomedPinnedMulti_v7_ep1_q136`, and unconditional Zhandry compressed-oracle
     QROM-Q1 128-bit PQ soundness `qrom_soundness_v7_inner_lb4_multi_128` (`_sub_one`, `_decay`)
     and `qrom_soundness_v7_ep1_q136_128` (`_sub_one`, `_decay`), plus preset specializations for
     `v7InnerLb4MultiFriParams mla`.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, mechanically verified
by `#guard_msgs in #print axioms` fences at the bottom of this file.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt5

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.Qrom

/-! ## 1. Pure `v7` Contractive Multi-Arity FRI Parameters & Query / Curve-List Bounds -/

/-- Pure `v7` inner `lb = 3` multi-arity FRI parameters (`logBlowup = 3`, `logFinalPolyLen = 8`,
`maxLogArity = mla` with default `4` for 16-ary folding or `3` for 8-ary folding,
`numQueries = 187`, `commitPowBits = 0`, `queryPowBits = 28`). -/
def v7InnerLb3MultiFriParams (mla : ℕ := 4) : FriParams where
  logBlowup := 3
  logFinalPolyLen := 8
  maxLogArity := mla
  numQueries := 187
  commitPowBits := 0
  queryPowBits := 28

/-- Pure `v7` inner `lb = 4` multi-arity FRI parameters (`logBlowup = 4`, `logFinalPolyLen = 8`,
`maxLogArity = mla` with default `4` for 16-ary folding or `3` for 8-ary folding,
`numQueries = 142`, `commitPowBits = 0`, `queryPowBits = 28`). -/
def v7InnerLb4MultiFriParams (mla : ℕ := 4) : FriParams where
  logBlowup := 4
  logFinalPolyLen := 8
  maxLogArity := mla
  numQueries := 142
  commitPowBits := 0
  queryPowBits := 28

/-- Pure `v7` Endpoint 1 `lb = 4` 8-ary FRI parameters (`logBlowup = 4`, `logFinalPolyLen = 8`,
`maxLogArity = 3`, `numQueries = 136`, `commitPowBits = 0`, `queryPowBits = 28`). -/
def v7Ep1Q136MultiFriParams : FriParams where
  logBlowup := 4
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 136
  commitPowBits := 0
  queryPowBits := 28

section ArithmeticInnerMulti

/-- Query soundness inequality for Pure `v7` inner `lb = 3` (`q ≥ 187`, `queryPowBits = 28`,
`θ = 401 / 1024`): `(401 / 1024) ^ q / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261`. -/
theorem v7_inner_lb3_query_le {q : ℕ} (hq : 187 ≤ q) :
    ((401 : ℝ) / 1024) ^ q / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 :=
  johnson_401_1024_ge_174_pow28_le_three_quarters_261 (by omega)

/-- `CDHZ25` `+2`-bit `4,096`-shard multi-target query union bound for Pure `v7` inner `lb = 3`
(`q ≥ 187`, `queryPowBits = 28`, `θ = 401 / 1024`):
`4096 * ((401 / 1024) ^ q / 2 ^ 28) ≤ (3 / 4) / 2 ^ 261`. -/
theorem v7_inner_lb3_4096_union_bound {q : ℕ} (hq : 187 ≤ q) :
    (4096 : ℝ) * (((401 : ℝ) / 1024) ^ q / (2 : ℝ) ^ 28) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have h174 := johnson_401_1024_ge_174_pow28_le_three_quarters_261 (q := 174) le_rfl
  have hmono : ((401 : ℝ) / 1024) ^ q ≤ ((401 : ℝ) / 1024) ^ 187 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have hsplit : ((401 : ℝ) / 1024) ^ 187 =
      ((401 : ℝ) / 1024) ^ 13 * ((401 : ℝ) / 1024) ^ 174 := by
    rw [← pow_add]
  have hfac : (4096 : ℝ) * ((401 : ℝ) / 1024) ^ 13 ≤ 1 := by norm_num
  calc (4096 : ℝ) * (((401 : ℝ) / 1024) ^ q / (2 : ℝ) ^ 28)
      ≤ (4096 : ℝ) * (((401 : ℝ) / 1024) ^ 187 / (2 : ℝ) ^ 28) := by gcongr
    _ = ((4096 : ℝ) * ((401 : ℝ) / 1024) ^ 13) *
          (((401 : ℝ) / 1024) ^ 174 / (2 : ℝ) ^ 28) := by
        rw [hsplit]; ring
    _ ≤ 1 * (((401 : ℝ) / 1024) ^ 174 / (2 : ℝ) ^ 28) := by gcongr
    _ = ((401 : ℝ) / 1024) ^ 174 / (2 : ℝ) ^ 28 := one_mul _
    _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := h174

/-- Query soundness inequality for Protocol `v7` `lb = 4` (`q ≥ 130`, covering both EP-1 `q = 136`
and inner `q ≥ 142`, `queryPowBits = 28`, `θ = 287 / 1024`):
`(287 / 1024) ^ q / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261`. -/
theorem v7_lb4_query_le {q : ℕ} (hq : 130 ≤ q) :
    ((287 : ℝ) / 1024) ^ q / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hmono : ((287 : ℝ) / 1024) ^ q ≤ ((287 : ℝ) / 1024) ^ 130 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have h10 : (287 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 82 := by norm_num
  have h130 : (287 : ℝ) ^ 130 ≤ (2 : ℝ) ^ 1066 := by
    calc (287 : ℝ) ^ 130 = ((287 : ℝ) ^ 10) ^ 13 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 82) ^ 13 := pow_le_pow_left₀ (by positivity) h10 13
      _ = (2 : ℝ) ^ 1066 := by rw [← pow_mul]
  have h1024 : (1024 : ℝ) ^ 130 = (2 : ℝ) ^ 1300 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul]
  have hbase : ((287 : ℝ) / 1024) ^ 130 / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [div_pow, div_div, h1024, ← pow_add]
    have hstep : (287 : ℝ) ^ 130 / (2 : ℝ) ^ (1300 + 28) ≤
        (2 : ℝ) ^ 1066 / (2 : ℝ) ^ (1300 + 28) :=
      div_le_div_of_nonneg_right h130 (by positivity)
    refine hstep.trans ?_
    have hsplit : (2 : ℝ) ^ (1300 + 28) = (2 : ℝ) ^ 1066 * (2 : ℝ) ^ 262 := by
      rw [← pow_add]
    have h262 : (2 : ℝ) ^ 262 = 2 * (2 : ℝ) ^ 261 := by
      rw [show (262 : ℕ) = 261 + 1 by decide, pow_succ']
    rw [hsplit, div_mul_eq_div_div, div_self (by positivity), h262, ← div_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (div_le_div_of_nonneg_right hmono (by positivity)).trans hbase

/-- `CDHZ25` `+2`-bit `4,096`-shard multi-target query union bound for Pure `v7` inner `lb = 4`
(`q ≥ 142`, `queryPowBits = 28`, `θ = 287 / 1024`):
`4096 * ((287 / 1024) ^ q / 2 ^ 28) ≤ (3 / 4) / 2 ^ 261`. -/
theorem v7_inner_lb4_4096_union_bound {q : ℕ} (hq : 142 ≤ q) :
    (4096 : ℝ) * (((287 : ℝ) / 1024) ^ q / (2 : ℝ) ^ 28) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have h130 := v7_lb4_query_le (q := 130) le_rfl
  have hmono : ((287 : ℝ) / 1024) ^ q ≤ ((287 : ℝ) / 1024) ^ 142 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have hsplit : ((287 : ℝ) / 1024) ^ 142 =
      ((287 : ℝ) / 1024) ^ 12 * ((287 : ℝ) / 1024) ^ 130 := by
    rw [← pow_add]
  have hfac : (4096 : ℝ) * ((287 : ℝ) / 1024) ^ 12 ≤ 1 := by norm_num
  calc (4096 : ℝ) * (((287 : ℝ) / 1024) ^ q / (2 : ℝ) ^ 28)
      ≤ (4096 : ℝ) * (((287 : ℝ) / 1024) ^ 142 / (2 : ℝ) ^ 28) := by gcongr
    _ = ((4096 : ℝ) * ((287 : ℝ) / 1024) ^ 12) *
          (((287 : ℝ) / 1024) ^ 130 / (2 : ℝ) ^ 28) := by
        rw [hsplit]; ring
    _ ≤ 1 * (((287 : ℝ) / 1024) ^ 130 / (2 : ℝ) ^ 28) := by gcongr
    _ = ((287 : ℝ) / 1024) ^ 130 / (2 : ℝ) ^ 28 := one_mul _
    _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := h130

/-- Sharp uniform `curveListCoeff` constant for Protocol `v7` inner `lb = 3`
(`B = 8`, `θ = 401 / 1024`, `Rmax = 9`, `Lmax = 28`):
`curveListCoeff (8 * 2 ^ k) (2 ^ k) ⌈(401 / 1024) * (8 * 2 ^ k)⌉₊ ≤ 400875440 * 2 ^ k`
for every `k : ℕ` (covering both `logFinalPolyLen = 8` and arbitrary `logFinalPolyLen`). -/
private theorem curveListCoeff_401_1024_multi_le (k : ℕ) :
    CurveListCAProof.curveListCoeff (8 * 2 ^ k) (2 ^ k)
      ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ k : ℕ) : ℝ)⌉₊ ≤ 400875440 * 2 ^ k := by
  by_cases hk7 : k < 7
  · interval_cases k
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 0 : ℕ) : ℝ)⌉₊ = 4 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]; unfold CurveListCAProof.curveListCoeff; norm_num
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 1 : ℕ) : ℝ)⌉₊ = 7 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 2 : ℕ) : ℝ)⌉₊ = 13 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 3 : ℕ) : ℝ)⌉₊ = 26 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 4 : ℕ) : ℝ)⌉₊ = 51 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 5 : ℕ) : ℝ)⌉₊ = 101 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
    · have hA : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ 6 : ℕ) : ℝ)⌉₊ = 201 := by
        rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
      rw [hA]
      simp only [CurveListCAProof.curveListCoeff, CurveListCAProof.gsDegY,
        CurveListCAProof.gsDegX, CurveListCAProof.gsMult]
      norm_num
  · have hk_ge : 7 ≤ k := Nat.le_of_not_lt hk7
    set m : ℕ := 2 ^ (k - 7)
    have hm_pos : 1 ≤ m := Nat.one_le_pow _ 2 two_pos
    have hd_eq : 2 ^ k = 128 * m := by
      dsimp only [m]
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, Nat.add_sub_cancel' hk_ge]
    have hn_eq : 8 * 2 ^ k = 1024 * m := by rw [hd_eq]; ring
    have hA_eq : ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ k : ℕ) : ℝ)⌉₊ = 401 * m := by
      have hval : ((401 : ℝ) / 1024) * ((8 * 2 ^ k : ℕ) : ℝ) = ((401 * m : ℕ) : ℝ) := by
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
        have hnd : n * d = 131072 * m ^ 2 := by rw [hn_eq, hd_eq]; ring
        have hA2 : A ^ 2 = 160801 * m ^ 2 := by dsimp only [A]; ring
        have hn_m : n = 1024 * m := hn_eq
        omega
      exact Nat.sub_eq_of_eq_add hadd.symm
    have hnum_lt : 2 * (d - 1) * n < 9 * (A ^ 2 - n * (d - 1)) := by
      rw [hden_eq]
      have hle : 2 * (d - 1) * n ≤ 2 * d * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (Nat.sub_le d 1))
      have h2dn : 2 * d * n = 262144 * m ^ 2 := by rw [hn_eq, hd_eq]; ring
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

set_option maxRecDepth 4000 in
/-- Sharpened `d ≥ 256` (`8 ≤ logFinalPolyLen`) curve-list coefficient bound for Protocol `v7`
`lb = 4` (`B = 16`, `θ = 287 / 1024`, `Rmax = 8`, `Lmax = 36`):
`curveListCoeff (16 * d) d A ≤ curveListRatioBound 16 8 36 * d`. -/
private theorem curveListCoeff_287_1024_multi_le {n d A : ℕ}
    (hd : 256 ≤ d) (hn : n = 16 * d)
    (hA_lo : 287 * n ≤ 1024 * A) (hA_hi : 1024 * (A - 1) < 287 * n)
    (hA_le : A ≤ n) (hA_pos : 1 ≤ A) :
    CurveListCAProof.curveListCoeff n d A ≤ curveListRatioBound 16 8 36 * d := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by rw [hn]; positivity
  unfold CurveListCAProof.curveListCoeff curveListRatioBound
  rw [ite_eq_right hd0, ite_eq_right hd1]
  set Δ : ℕ := 16 * 287 ^ 2 - 1024 ^ 2
  have hΔ_val : Δ = 269328 := by decide
  have hden_lb : Δ * d * n ≤ 1024 ^ 2 * (A ^ 2 - n * (d - 1)) := by
    have hsq : 287 ^ 2 * n ^ 2 ≤ 1024 ^ 2 * A ^ 2 := by
      calc 287 ^ 2 * n ^ 2 = (287 * n) ^ 2 := by ring
        _ ≤ (1024 * A) ^ 2 := Nat.pow_le_pow_left hA_lo 2
        _ = 1024 ^ 2 * A ^ 2 := by ring
    have hpn2 : 287 ^ 2 * n ^ 2 = 16 * 287 ^ 2 * d * n := by rw [hn]; ring
    have hnd1 : 1024 ^ 2 * (n * (d - 1)) ≤ 1024 ^ 2 * d * n := by
      calc 1024 ^ 2 * (n * (d - 1)) = 1024 ^ 2 * (d - 1) * n := by ring
        _ ≤ 1024 ^ 2 * d * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_left (1024 ^ 2) (Nat.sub_le d 1))
    have hadd : Δ * d * n + 1024 ^ 2 * (n * (d - 1)) ≤ 1024 ^ 2 * A ^ 2 := by
      have hsum : Δ * d * n + 1024 ^ 2 * d * n = 16 * 287 ^ 2 * d * n := by
        have h1 : Δ + 1024 ^ 2 = 16 * 287 ^ 2 := by decide
        calc Δ * d * n + 1024 ^ 2 * d * n = (Δ + 1024 ^ 2) * d * n := by ring
          _ = 16 * 287 ^ 2 * d * n := by rw [h1]
      calc Δ * d * n + 1024 ^ 2 * (n * (d - 1))
          ≤ Δ * d * n + 1024 ^ 2 * d * n := Nat.add_le_add_left hnd1 _
        _ = 16 * 287 ^ 2 * d * n := hsum
        _ = 287 ^ 2 * n ^ 2 := hpn2.symm
        _ ≤ 1024 ^ 2 * A ^ 2 := hsq
    rw [Nat.mul_sub_left_distrib]
    exact Nat.le_sub_of_add_le hadd
  set r0 := (2 * (d - 1) * n) / (A ^ 2 - n * (d - 1))
  have hr0_mul : r0 * Δ * d ≤ 2 * 1024 ^ 2 * (d - 1) := by
    have h1 : r0 * (A ^ 2 - n * (d - 1)) ≤ 2 * (d - 1) * n := Nat.div_mul_le_self _ _
    have h2 : (r0 * Δ * d) * n ≤ (2 * 1024 ^ 2 * (d - 1)) * n := by
      calc (r0 * Δ * d) * n = r0 * (Δ * d * n) := by ring
        _ ≤ r0 * (1024 ^ 2 * (A ^ 2 - n * (d - 1))) := Nat.mul_le_mul_left r0 hden_lb
        _ = 1024 ^ 2 * (r0 * (A ^ 2 - n * (d - 1))) := by ring
        _ ≤ 1024 ^ 2 * (2 * (d - 1) * n) := Nat.mul_le_mul_left (1024 ^ 2) h1
        _ = (2 * 1024 ^ 2 * (d - 1)) * n := by ring
    exact Nat.le_of_mul_le_mul_right h2 hn_pos
  have hr_le : CurveListCAProof.gsMult n d A ≤ 8 := by
    have hr0_le : r0 * Δ ≤ 2 * 1024 ^ 2 := by
      have h1 : (r0 * Δ) * d ≤ (2 * 1024 ^ 2) * d :=
        hr0_mul.trans (Nat.mul_le_mul_left (2 * 1024 ^ 2) (Nat.sub_le d 1))
      exact Nat.le_of_mul_le_mul_right h1 hd_pos
    show r0 + 1 ≤ 8
    omega
  have hL_le : CurveListCAProof.gsDegY n d A ≤ 36 := by
    have hqA_le : 1024 * A ≤ 287 * 16 * d + 1024 := by
      have h1 : 1024 * A = 1024 * (A - 1) + 1024 := by
        calc 1024 * A = 1024 * ((A - 1) + 1) := by rw [Nat.sub_add_cancel hA_pos]
          _ = 1024 * (A - 1) + 1024 := by ring
      rw [h1]
      rw [hn] at hA_hi
      omega
    have hDX_le : 1024 * CurveListCAProof.gsDegX n d A ≤ 8 * (287 * 16 * d + 1024) := by
      have h1 : CurveListCAProof.gsDegX n d A ≤ 8 * A := by
        unfold CurveListCAProof.gsDegX
        exact (Nat.sub_le _ 1).trans (Nat.mul_le_mul_right A hr_le)
      calc 1024 * CurveListCAProof.gsDegX n d A
          ≤ 1024 * (8 * A) := Nat.mul_le_mul_left 1024 h1
        _ = 8 * (1024 * A) := by ring
        _ ≤ 8 * (287 * 16 * d + 1024) := Nat.mul_le_mul_left 8 hqA_le
    have hDX_lt : CurveListCAProof.gsDegX n d A < 37 * (d - 1) := by omega
    unfold CurveListCAProof.gsDegY
    rw [ite_eq_right (by omega)]
    have hdiv_lt : CurveListCAProof.gsDegX n d A / (d - 1) < 37 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hDX_lt
    omega
  set r := CurveListCAProof.gsMult n d A
  set D_X := CurveListCAProof.gsDegX n d A
  set L_Y := CurveListCAProof.gsDegY n d A
  set D_Z1 := (r + 1) * L_Y
  have hDZ1_le : D_Z1 ≤ (8 + 1) * 36 :=
    Nat.mul_le_mul (Nat.add_le_add_right hr_le 1) hL_le
  have hDX_le : D_X ≤ 8 * 16 * d := by
    have h1 : D_X ≤ r * A := Nat.sub_le _ 1
    calc D_X ≤ r * A := h1
      _ ≤ 8 * n := Nat.mul_le_mul hr_le hA_le
      _ = 8 * 16 * d := by rw [hn]; ring
  have hterm1 : (2 * L_Y + 1) * D_X ≤ ((2 * 36 + 1) * 8 * 16) * d := by
    calc (2 * L_Y + 1) * D_X ≤ (2 * 36 + 1) * (8 * 16 * d) := Nat.mul_le_mul (by omega) hDX_le
      _ = ((2 * 36 + 1) * 8 * 16) * d := by ring
  have hB3_le : ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1 ≤
      (((36 ^ 2 + 4 * 36 + 4) + 2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * ((8 + 1) * 36)) * d := by
    have hsq : L_Y ^ 2 ≤ 36 ^ 2 := Nat.pow_le_pow_left hL_le 2
    have h1 : L_Y ^ 2 + 4 * L_Y + 4 ≤ (36 ^ 2 + 4 * 36 + 4) * d := by
      have : L_Y ^ 2 + 4 * L_Y + 4 ≤ 36 ^ 2 + 4 * 36 + 4 := by omega
      exact this.trans (Nat.le_mul_of_pos_right _ hd_pos)
    have h2 : 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤
        (2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * d := by
      calc 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)
          = (2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * d := by ring
        _ ≤ (2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul (by omega) (by omega))
    calc ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1
        ≤ ((36 ^ 2 + 4 * 36 + 4) * d + (2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * d) * ((8 + 1) * 36) :=
          Nat.mul_le_mul (Nat.add_le_add h1 h2) hDZ1_le
      _ = (((36 ^ 2 + 4 * 36 + 4) + 2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * ((8 + 1) * 36)) * d := by
          ring
  have hB4_le : (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y) ≤
      ((4 * 36 + 2) * ((8 + 1) * 36) + 16 * ((8 + 1) * 36 + 36)) * d := by
    have h1 : (4 * L_Y + 2) * D_Z1 ≤ ((4 * 36 + 2) * ((8 + 1) * 36)) * d :=
      (Nat.mul_le_mul (by omega) hDZ1_le).trans (Nat.le_mul_of_pos_right _ hd_pos)
    have h2 : n * (D_Z1 + L_Y) ≤ (16 * ((8 + 1) * 36 + 36)) * d := by
      rw [hn]
      calc (16 * d) * (D_Z1 + L_Y) = (16 * (D_Z1 + L_Y)) * d := by ring
        _ ≤ (16 * ((8 + 1) * 36 + 36)) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul_left 16 (Nat.add_le_add hDZ1_le hL_le))
    calc (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)
        ≤ ((4 * 36 + 2) * ((8 + 1) * 36)) * d + (16 * ((8 + 1) * 36 + 36)) * d :=
          Nat.add_le_add h1 h2
      _ = ((4 * 36 + 2) * ((8 + 1) * 36) + 16 * ((8 + 1) * 36 + 36)) * d := by ring
  have hterm2 : 2 * D_Z1 + L_Y * max (((L_Y ^ 2 + 4 * L_Y + 4) +
        2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
        ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤
      (2 * ((8 + 1) * 36) + 36 * max
        (((36 ^ 2 + 4 * 36 + 4) + 2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * ((8 + 1) * 36))
        ((4 * 36 + 2) * ((8 + 1) * 36) + 16 * ((8 + 1) * 36 + 36))) * d := by
    have h2Z : 2 * D_Z1 ≤ (2 * ((8 + 1) * 36)) * d :=
      (Nat.mul_le_mul_left 2 hDZ1_le).trans (Nat.le_mul_of_pos_right _ hd_pos)
    have hmax : max (((L_Y ^ 2 + 4 * L_Y + 4) +
          2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
          ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤
        max (((36 ^ 2 + 4 * 36 + 4) + 2 * 36 * (36 ^ 2 + 4 * 36 + 1)) * ((8 + 1) * 36))
          ((4 * 36 + 2) * ((8 + 1) * 36) + 16 * ((8 + 1) * 36 + 36)) * d :=
      max_le (hB3_le.trans (Nat.mul_le_mul_right d (le_max_left _ _)))
        (hB4_le.trans (Nat.mul_le_mul_right d (le_max_right _ _)))
    calc 2 * D_Z1 + L_Y * max _ _
        ≤ (2 * ((8 + 1) * 36)) * d + 36 * (max _ _ * d) :=
          Nat.add_le_add h2Z (Nat.mul_le_mul hL_le hmax)
      _ = (2 * ((8 + 1) * 36) + 36 * max _ _) * d := by ring
  exact max_le
    (hterm1.trans (Nat.mul_le_mul_right d ((le_max_left _ _).trans (le_max_right _ _))))
    (hterm2.trans (Nat.mul_le_mul_right d ((le_max_right _ _).trans (le_max_right _ _))))

private theorem rbrSound_pcsTensorPMulti_of_nonempty_inner {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Fintype K]
    {M : StarkModel F EF K} {sys : System F D} (hcap : 0 < sys.fri.maxLogArity) {θ : ℝ}
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ1 : θ ≤ 1) (v : ShardView F EF D K) (hs : SupportedP M sys v)
    (h : (v.pshape M sys).flatten ≠ [] →
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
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
  have hzero : ∀ j, (hs.paramsMulti hcap).numClaims j = 0 := fun j => by
    show (levelClaims sys.fri.logBlowup (v.pshape M sys) _ _).length = 0
    rw [levelClaims, hnil]; rfl
  intro i hi t msg hd
  refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc fun _ =>
    doomedTensorMulti_of_not_claimsFail ?_
  rintro ⟨j, -, hfail⟩
  refine hfail ⟨_, Finset.Subset.refl _, mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1,
    fun k => ?_⟩
  exact absurd (lt_of_lt_of_eq k.isLt (hzero j)) (Nat.not_lt_zero _)

private theorem length_transcriptMsgs_inner {Msg Chal : Type} :
    ∀ {i : ℕ} (t : Transcript Msg (fun _ => Chal) i), (transcriptMsgs t).length = i
  | _, .nil => rfl
  | _, .snoc t _ _ => by simp [transcriptMsgs, length_transcriptMsgs_inner t]

private theorem length_transcriptChals_inner {Msg Chal : Type} :
    ∀ {i : ℕ} (t : Transcript Msg (fun _ => Chal) i), (transcriptChals t).length = i
  | _, .nil => rfl
  | _, .snoc t _ _ => by simp [transcriptChals, length_transcriptChals_inner t]

end ArithmeticInnerMulti

/-! ## 2. Inner `lb = 3` Multi-Arity Tensor PCS `RbrSound` (`θ = 401 / 1024`, `(3 / 4) / 2 ^ 261`) -/

section MultiPcsV7InnerLb3

set_option maxRecDepth 4000 in
/-- **100% Unconditional Tier-2 Multi-Arity Johnson `RbrSound` for Pure `v7` inner `lb = 3`**
(`params.logBlowup = 3`, `174 ≤ params.numQueries` — including `187 ≤ params.numQueries` —
`params.queryPowBits = 28`, `θ = 401 / 1024`, per-round error `(3 / 4) / 2 ^ 261`), for ANY
valid per-round folding schedule `arities` (covering 2/4/8/16-ary folding) and any shape with
`logMaxHeight ≤ 32`, `kCol + kOpen ≤ 32`, and `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 33`. -/
theorem rbrSound_pcsTensorMulti_v7_inner_lb3_of_budget (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ)
    (hbl : params.logBlowup = 3) (hqn : 174 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hbudget : (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
        2 ^ logMaxHeight params.logBlowup shape ≤ 2 ^ 33) :
    let wf := goldilocksExt5_wellFormed params shape hmax
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti params shape arities) (401 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  intro wf hsum P
  set H := logMaxHeight params.logBlowup shape
  set K := tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)
  set Cd : ℕ := 400875440
  set cT : ℝ := ((Cd : ℝ) / 8) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hθ0 : (0 : ℝ) < (401 : ℝ) / 1024 := by norm_num
  have hθ1 : (401 : ℝ) / 1024 ≤ 1 := by norm_num
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((401 : ℝ) / 1024) ^ 2 := by
    rw [hbl]; norm_num
  have hH_eq : H = arities.sum + 3 + params.logFinalPolyLen := by
    unfold FriParams.logFinalHeight at hsum_eq
    dsimp only [H] at hsum_eq ⊢
    rw [hbl] at hsum_eq ⊢
    omega
  have hcoeff_level : ∀ (c k : ℕ), c ≤ arities.sum → 2 ≤ k →
      CurveListCAProof.curveListThreshold (2 ^ (H - c))
        (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)
        ⌈((401 : ℝ) / 1024) * (2 : ℝ) ^ (H - c)⌉₊ k ≤
      (k - 1) * (Cd * (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)) := by
    intro c k hc hk2
    set e : ℕ := arities.sum - c + params.logFinalPolyLen
    have hdc_eq : 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen = 2 ^ e := by
      dsimp only [e]; rw [pow_add]
    have hnc_eq : 2 ^ (H - c) = 8 * 2 ^ e := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      congr 1; omega
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff (8 * 2 ^ e) (2 ^ e)
      ⌈((401 : ℝ) / 1024) * ((8 * 2 ^ e : ℕ) : ℝ)⌉₊ k hk2
    have hnat2 := curveListCoeff_401_1024_multi_le e
    have hnc_cast : ((8 * 2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by
      rw [← hnc_eq]; push_cast; rfl
    rw [hnc_eq, hdc_eq, ← hnc_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((401 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤ cT := by
    intro j _
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_le : 8 * (2 ^ (arities.sum - cumLogArity arities j) *
        2 ^ params.logFinalPolyLen) ≤ 2 ^ H := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((401 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) *
          2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (8 : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) *
        2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (Cd : ℝ) * _ * 8 = (Cd : ℝ) * (8 * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hT_fold : ∀ i < arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((401 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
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
    have hdj_le : 8 * (2 ^ (arities.sum - cumLogArity arities i) *
        2 ^ params.logFinalPolyLen) ≤ 2 ^ H := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hnat' : CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((401 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) ≤
        Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
      rw [Nat.add_sub_cancel] at hnat
      calc _ ≤ 2 ^ arities.getD i 1 * (Cd * (2 ^ (arities.sum - cumLogArity arities (i + 1)) *
              2 ^ params.logFinalPolyLen)) := hnat
        _ = Cd * (2 ^ arities.getD i 1 * (2 ^ (arities.sum - cumLogArity arities (i + 1)) *
              2 ^ params.logFinalPolyLen)) := by ring
        _ = Cd * (2 ^ (arities.sum - cumLogArity arities i) *
              2 ^ params.logFinalPolyLen) := by rw [hmd]
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((401 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) *
          2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by exact_mod_cast hnat'
    have hBdj : (8 : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) *
        2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (Cd : ℝ) * _ * 8 = (Cd : ℝ) * (8 * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hcardK : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ : (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ 3) /
      (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ 3)) * (1 - (401 : ℝ) / 1024) ≤ 6 := by
    norm_num
  have hLJ' : (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤ 6 * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H32 : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 32 := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM_exact : (Cd + 8 * 7) * 2 ^ 64 ≤ 8 * Goldilocks.order ^ 5 := by
    dsimp only [Cd]
    unfold Goldilocks.order
    norm_num
  have hα_exact : 4 * 2 ^ 261 * (Cd + 96) * 2 ^ 33 ≤ 3 * 8 * Goldilocks.order ^ 5 := by
    dsimp only [Cd]
    unfold Goldilocks.order
    rw [show (261 : ℕ) = 131 + 130 by decide, pow_add]
    norm_num
  have hCd_nn : (0 : ℝ) ≤ (Cd : ℝ) := Nat.cast_nonneg _
  have hKM : (cT + (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
      Fintype.card Fp5Model := by
    rw [hcardK]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    have hpowK : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ 32 := by
      exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hsum1 : cT + (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 8 * 7) / 8 = (Cd : ℝ) / 8 + 6 + 1 := by ring
      have hmulH : ((Cd : ℝ) / 8 + 6) * (2 : ℝ) ^ H ≤ ((Cd : ℝ) / 8 + 6) * (2 : ℝ) ^ 32 :=
        mul_le_mul_of_nonneg_left h2H32 (add_nonneg (div_nonneg hCd_nn (by norm_num)) (by norm_num))
      dsimp only [cT]
      rw [hdiv]
      linarith
    have hprod1 : (cT + (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
        (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 64 := by
      have hbase1_nn : (0 : ℝ) ≤ (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 32 :=
        mul_nonneg (div_nonneg (add_nonneg hCd_nn (by norm_num)) (by norm_num)) (by norm_num)
      calc _ ≤ ((((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 32 :=
            mul_le_mul hsum1 hpowK (by positivity) hbase1_nn
        _ = (((Cd : ℝ) + 8 * 7) / 8) * (2 : ℝ) ^ 64 := by
            rw [mul_assoc, ← pow_add]
    refine hprod1.trans ?_
    have hKM_r : ((Cd : ℝ) + 8 * 7) * (2 : ℝ) ^ 64 ≤ 8 * (Goldilocks.order : ℝ) ^ 5 := by
      exact_mod_cast hKM_exact
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hfrac : (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ 33 / ((Goldilocks.order : ℝ) ^ 5) ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 261 * ((Cd : ℝ) + 96) * (2 : ℝ) ^ 33 ≤
        3 * 8 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast hα_exact
    have ht261 : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
    generalize (2 : ℝ) ^ 261 = t261 at hα_r ht261 ⊢
    rw [div_le_div_iff₀ hord_pos ht261]
    have heq : ((Cd : ℝ) + 96) / 8 * (2 : ℝ) ^ 33 * t261 =
        (4 * t261 * ((Cd : ℝ) + 96) * (2 : ℝ) ^ 33) / 32 := by ring
    rw [heq, div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
    exact hα_r.trans_eq (by ring)
  have hcoeff96_nn : (0 : ℝ) ≤ ((Cd : ℝ) + 96) / 8 :=
    div_nonneg (add_nonneg hCd_nn (by norm_num)) (by norm_num)
  have hεα : (K : ℝ) *
      (cT + 2 * (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H)) / Fintype.card Fp5Model ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hcardK]
    have hcomb2 : cT + 2 * (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ H := by
      have h2LJ : 2 * (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤ 12 * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      dsimp only [cT]
      have hdiv : ((Cd : ℝ) + 96) / 8 = (Cd : ℝ) / 8 + 12 := by ring
      rw [hdiv, add_mul]
      linarith
    have hbud_r : (K : ℝ) * (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hbudget
    have hnum : (K : ℝ) *
        (cT + 2 * (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H)) ≤
        (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ 33 := by
      calc _ ≤ (K : ℝ) * ((((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ H) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ = (((Cd : ℝ) + 96) / 8) * ((K : ℝ) * (2 : ℝ) ^ H) := by ring
        _ ≤ (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ 33 :=
            mul_le_mul_of_nonneg_left hbud_r hcoeff96_nn
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hfrac
  have hεβ : (cT + (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H)) /
      Fintype.card Fp5Model / 2 ^ params.commitPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hcardK]
    have hLJ_nn : 0 ≤ (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) := by
      rw [hbl]; positivity
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    have hnum : cT + (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 96) / 8) * (2 : ℝ) ^ 33 := by
      have hdiv : ((Cd : ℝ) + 96) / 8 = (Cd : ℝ) / 8 + 12 := by ring
      have h2H33 : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 33 := h2H32.trans (by norm_num)
      have h1 : cT + (((401 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((401 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (401 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / 8 + 12) * (2 : ℝ) ^ H := by
        dsimp only [cT]
        have hposH : (0 : ℝ) ≤ (2 : ℝ) ^ H := by positivity
        linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H33
        (add_nonneg (div_nonneg hCd_nn (by norm_num)) (by norm_num)))
    refine (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans ?_
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hfrac
  have hq : ((401 : ℝ) / 1024) ^ params.numQueries / 2 ^ params.queryPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hqpow]
    exact johnson_401_1024_ge_174_pow28_le_three_quarters_261 hqn
  exact rbrSound_pcsTensorMulti_johnson_log_of_curveListCA goldilocksExt5_fieldModel
    params shape arities wf hpos hsum curveListCA_fp5 hsum_eq hθ0 hθ1 hgap
    hcT0 hT_batch hT_fold hKM hεα hεβ hq

/-- **100% Unconditional Tier-2 Multi-Arity Johnson `RbrSound` for Pure `v7` inner `lb = 3`**
(`θ = 401 / 1024`, per-round error `(3 / 4) / 2 ^ 261`) at the full runtime tensor cap
`kCol + kOpen ≤ 32` and `logMaxHeight ≤ 28` (up to `2 ^ 25 = 33,554,432` trace rows per shard,
`2 ^ 28` LDE domain points), for ALL valid multi-arity schedules `arities` (covering 8-ary
`mla = 3` and 16-ary `mla = 4`). -/
theorem rbrSound_pcsTensorMulti_v7_inner_lb3_full (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ)
    (hbl : params.logBlowup = 3) (hqn : 174 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 28)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt5_wellFormed params shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti params shape arities) (401 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hbudget : (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
      2 ^ logMaxHeight params.logBlowup shape ≤ 2 ^ 33 := by
    calc (tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
          2 ^ logMaxHeight params.logBlowup shape
        ≤ 32 * 2 ^ 28 := Nat.mul_le_mul hk (Nat.pow_le_pow_right two_pos hmax)
      _ = 2 ^ 33 := by decide
  exact rbrSound_pcsTensorMulti_v7_inner_lb3_of_budget params shape arities hbl hqn hqpow
    (hmax.trans (by decide)) hpos hsum_eq hk hbudget

/-- **Pinned-shape multi-arity tensor PCS `RbrSound` for Pure `v7` inner `lb = 3`**
(`logBlowup = 3`, `174 ≤ numQueries` — including `q ≥ 187` — `queryPowBits = 28`,
`0 < maxLogArity` — covering `mla = 3` and `mla = 4` — `θ = 401 / 1024`, error `(3 / 4) / 2 ^ 261`),
for every shard accepted by the pinned verifier (`SupportedP starkModel sys v`) when
`sys.maxLogDegree ≤ 25`. -/
theorem rbrSound_pcsTensorPMulti_v7_inner_lb3 {D : Type} (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt5 D Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (401 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 261 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty_inner hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 28 := by
    have h1 := hs.height
    omega
  exact rbrSound_pcsTensorMulti_v7_inner_lb3_full sys.fri (v.pshape starkModel sys)
    (scheduleOfShape sys.fri (v.pshape starkModel sys)) hbl hqn hqpow hmax
    (scheduleOfShape_pos hcap) hsum_eq hs.cap

end MultiPcsV7InnerLb3

/-! ## 3. Inner & EP-1 `lb = 4` Multi-Arity Tensor PCS `RbrSound` (`θ = 287 / 1024`, `(3 / 4) / 2 ^ 261`) -/

section MultiPcsV7Lb4

set_option maxRecDepth 4000 in
/-- **100% Unconditional Tier-2 Multi-Arity Johnson `RbrSound` for Protocol `v7` `lb = 4`**
(`params.logBlowup = 4`, `8 ≤ params.logFinalPolyLen`, `130 ≤ params.numQueries` — covering
both EP-1 `q = 136` and inner `q ≥ 142` — `params.queryPowBits = 28`, `θ = 287 / 1024`,
per-round error `(3 / 4) / 2 ^ 261`), for ANY valid per-round folding schedule `arities`
(covering 2/4/8/16-ary folding) and any shape with `logMaxHeight ≤ 32`, `kCol + kOpen ≤ 32`,
and `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 32`. -/
theorem rbrSound_pcsTensorMulti_v7_lb4_of_budget (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ)
    (hbl : params.logBlowup = 4) (hlfp : 8 ≤ params.logFinalPolyLen)
    (hqn : 130 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hbudget : (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
        2 ^ logMaxHeight params.logBlowup shape ≤ 2 ^ 32) :
    let wf := goldilocksExt5_wellFormed params shape hmax
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti params shape arities) (287 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  intro wf hsum P
  set H := logMaxHeight params.logBlowup shape
  set K := tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)
  set Cd : ℕ := curveListRatioBound 16 8 36
  set cT : ℝ := ((Cd : ℝ) / 16) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hθ0 : (0 : ℝ) < (287 : ℝ) / 1024 := by norm_num
  have hθ1 : (287 : ℝ) / 1024 ≤ 1 := by norm_num
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((287 : ℝ) / 1024) ^ 2 := by
    rw [hbl]; norm_num
  have hH_eq : H = arities.sum + 4 + params.logFinalPolyLen := by
    unfold FriParams.logFinalHeight at hsum_eq
    dsimp only [H] at hsum_eq ⊢
    rw [hbl] at hsum_eq ⊢
    omega
  have hcoeff_level : ∀ (c k : ℕ), c ≤ arities.sum → 2 ≤ k →
      CurveListCAProof.curveListThreshold (2 ^ (H - c))
        (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - c)⌉₊ k ≤
      (k - 1) * (Cd * (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)) := by
    intro c k hc hk2
    set nc : ℕ := 2 ^ (H - c)
    set dc : ℕ := 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen
    set Ac : ℕ := ⌈((287 : ℝ) / 1024) * (nc : ℝ)⌉₊
    have hnc_eq : nc = 16 * dc := by
      dsimp only [nc, dc]
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
      congr 1; omega
    have hdc_ge : 256 ≤ dc := by
      dsimp only [dc]
      have h1 : 1 ≤ 2 ^ (arities.sum - c) := Nat.one_le_pow _ 2 two_pos
      have h2 : 2 ^ 8 ≤ 2 ^ params.logFinalPolyLen := Nat.pow_le_pow_right two_pos hlfp
      calc 256 = 1 * 2 ^ 8 := by decide
        _ ≤ 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen := Nat.mul_le_mul h1 h2
    have hnc_pos : 0 < nc := pow_pos two_pos _
    have hprod_pos : (0 : ℝ) < ((287 : ℝ) / 1024) * (nc : ℝ) :=
      mul_pos hθ0 (Nat.cast_pos.mpr hnc_pos)
    have hAc_pos : 1 ≤ Ac := Nat.ceil_pos.mpr hprod_pos
    have hAc_le : Ac ≤ nc := by
      apply Nat.ceil_le.mpr
      calc ((287 : ℝ) / 1024) * (nc : ℝ) ≤ 1 * (nc : ℝ) :=
            mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
        _ = (nc : ℝ) := one_mul _
    have hAc_lo : 287 * nc ≤ 1024 * Ac := by
      have h1 : ((287 : ℝ) / 1024) * (nc : ℝ) ≤ (Ac : ℝ) := Nat.le_ceil _
      have h2 : (287 : ℝ) * (nc : ℝ) ≤ (1024 : ℝ) * (Ac : ℝ) := by linarith
      exact_mod_cast h2
    have hAc_hi : 1024 * (Ac - 1) < 287 * nc := by
      have h1 : (Ac : ℝ) < ((287 : ℝ) / 1024) * (nc : ℝ) + 1 := Nat.ceil_lt_add_one hprod_pos.le
      have h2 : (1024 : ℝ) * ((Ac - 1 : ℕ) : ℝ) < (287 : ℝ) * (nc : ℝ) := by
        rw [Nat.cast_sub hAc_pos, Nat.cast_one]
        linarith
      exact_mod_cast h2
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff nc dc Ac k hk2
    have hnat2 := curveListCoeff_287_1024_multi_le hdc_ge hnc_eq hAc_lo hAc_hi hAc_le hAc_pos
    have hnc_cast : ((nc : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by dsimp only [nc]; push_cast; rfl
    rw [← hnc_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤ cT := by
    intro j _
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_le : 16 * (2 ^ (arities.sum - cumLogArity arities j) *
        2 ^ params.logFinalPolyLen) ≤ 2 ^ H := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) *
          2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (16 : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) *
        2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (Cd : ℝ) * _ * 16 = (Cd : ℝ) * (16 * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hT_fold : ∀ i < arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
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
    have hdj_le : 16 * (2 ^ (arities.sum - cumLogArity arities i) *
        2 ^ params.logFinalPolyLen) ≤ 2 ^ H := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hnat' : CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) ≤
        Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
      rw [Nat.add_sub_cancel] at hnat
      calc _ ≤ 2 ^ arities.getD i 1 * (Cd * (2 ^ (arities.sum - cumLogArity arities (i + 1)) *
              2 ^ params.logFinalPolyLen)) := hnat
        _ = Cd * (2 ^ arities.getD i 1 * (2 ^ (arities.sum - cumLogArity arities (i + 1)) *
              2 ^ params.logFinalPolyLen)) := by ring
        _ = Cd * (2 ^ (arities.sum - cumLogArity arities i) *
              2 ^ params.logFinalPolyLen) := by rw [hmd]
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) *
          2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by exact_mod_cast hnat'
    have hBdj : (16 : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) *
        2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (Cd : ℝ) * _ * 16 = (Cd : ℝ) * (16 * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hcardK : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ : (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ 4) /
      (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ 4)) * (1 - (287 : ℝ) / 1024) ≤ 10 := by
    norm_num
  have hLJ' : (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤ 10 * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H32 : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 32 := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM_exact : (Cd + 16 * 11) * 2 ^ 64 ≤ 16 * Goldilocks.order ^ 5 := by
    dsimp only [Cd]
    unfold curveListRatioBound Goldilocks.order
    norm_num
  have hα_exact : 4 * 2 ^ 261 * (Cd + 16 * 20) * 2 ^ 32 ≤ 3 * 16 * Goldilocks.order ^ 5 := by
    dsimp only [Cd]
    unfold curveListRatioBound Goldilocks.order
    rw [show (261 : ℕ) = 200 + 61 by decide, pow_add]
    norm_num
  have hCd_nn : (0 : ℝ) ≤ (Cd : ℝ) := Nat.cast_nonneg _
  have hKM : (cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
      Fintype.card Fp5Model := by
    rw [hcardK]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    have hpowK : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ 32 := by
      exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hsum1 : cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + 16 * 11) / 16) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 16 * 11) / 16 = (Cd : ℝ) / 16 + 10 + 1 := by ring
      have hmulH : ((Cd : ℝ) / 16 + 10) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / 16 + 10) * (2 : ℝ) ^ 32 :=
        mul_le_mul_of_nonneg_left h2H32 (add_nonneg (div_nonneg hCd_nn (by norm_num)) (by norm_num))
      dsimp only [cT]
      rw [hdiv]
      linarith
    have hprod1 : (cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
        (((Cd : ℝ) + 16 * 11) / 16) * (2 : ℝ) ^ 64 := by
      have hbase1_nn : (0 : ℝ) ≤ (((Cd : ℝ) + 16 * 11) / 16) * (2 : ℝ) ^ 32 :=
        mul_nonneg (div_nonneg (add_nonneg hCd_nn (by norm_num)) (by norm_num)) (by norm_num)
      calc _ ≤ ((((Cd : ℝ) + 16 * 11) / 16) * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 32 :=
            mul_le_mul hsum1 hpowK (by positivity) hbase1_nn
        _ = (((Cd : ℝ) + 16 * 11) / 16) * (2 : ℝ) ^ 64 := by
            rw [mul_assoc, ← pow_add]
    refine hprod1.trans ?_
    have hKM_r : ((Cd : ℝ) + 16 * 11) * (2 : ℝ) ^ 64 ≤ 16 * (Goldilocks.order : ℝ) ^ 5 := by
      exact_mod_cast hKM_exact
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hfrac : (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 / ((Goldilocks.order : ℝ) ^ 5) ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 261 * ((Cd : ℝ) + 16 * 20) * (2 : ℝ) ^ 32 ≤
        3 * 16 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast hα_exact
    have ht261 : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
    generalize (2 : ℝ) ^ 261 = t261 at hα_r ht261 ⊢
    rw [div_le_div_iff₀ hord_pos ht261]
    linarith
  have hcoeff20_nn : (0 : ℝ) ≤ ((Cd : ℝ) + 16 * 20) / 16 :=
    div_nonneg (add_nonneg hCd_nn (by norm_num)) (by norm_num)
  have hεα : (K : ℝ) *
      (cT + 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H)) / Fintype.card Fp5Model ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hcardK]
    have hcomb2 : cT + 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ H := by
      have h2LJ : 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤ 20 * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      dsimp only [cT]
      have hdiv : ((Cd : ℝ) + 16 * 20) / 16 = (Cd : ℝ) / 16 + 20 := by ring
      rw [hdiv, add_mul]
      linarith
    have hbud_r : (K : ℝ) * (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 32 := by exact_mod_cast hbudget
    have hnum : (K : ℝ) *
        (cT + 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H)) ≤
        (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 := by
      calc _ ≤ (K : ℝ) * ((((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ H) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ = (((Cd : ℝ) + 16 * 20) / 16) * ((K : ℝ) * (2 : ℝ) ^ H) := by ring
        _ ≤ (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 :=
            mul_le_mul_of_nonneg_left hbud_r hcoeff20_nn
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hfrac
  have hεβ : (cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H)) /
      Fintype.card Fp5Model / 2 ^ params.commitPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hcardK]
    have hLJ_nn : 0 ≤ (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) := by
      rw [hbl]; positivity
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    have hnum : cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 16 * 20) / 16 = (Cd : ℝ) / 16 + 20 := by ring
      have h1 : cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / 16 + 20) * (2 : ℝ) ^ H := by
        dsimp only [cT]
        have hposH : (0 : ℝ) ≤ (2 : ℝ) ^ H := by positivity
        linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H32
        (add_nonneg (div_nonneg hCd_nn (by norm_num)) (by norm_num)))
    refine (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans ?_
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hfrac
  have hq : ((287 : ℝ) / 1024) ^ params.numQueries / 2 ^ params.queryPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hqpow]
    exact v7_lb4_query_le hqn
  exact rbrSound_pcsTensorMulti_johnson_log_of_curveListCA goldilocksExt5_fieldModel
    params shape arities wf hpos hsum curveListCA_fp5 hsum_eq hθ0 hθ1 hgap
    hcT0 hT_batch hT_fold hKM hεα hεβ hq

/-- **100% Unconditional Tier-2 Multi-Arity Johnson `RbrSound` for Protocol `v7` `lb = 4`**
(`θ = 287 / 1024`, per-round error `(3 / 4) / 2 ^ 261`) at the full runtime tensor cap
`kCol + kOpen ≤ 32` and `logMaxHeight ≤ 27` (up to `2 ^ 23 = 8,388,608` trace rows per shard,
`2 ^ 27` LDE domain points), for ALL valid multi-arity schedules `arities` (covering 8-ary
`mla = 3` and 16-ary `mla = 4`). -/
theorem rbrSound_pcsTensorMulti_v7_lb4_full (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ)
    (hbl : params.logBlowup = 4) (hlfp : 8 ≤ params.logFinalPolyLen)
    (hqn : 130 ≤ params.numQueries) (hqpow : params.queryPowBits = 28)
    (hmax : logMaxHeight params.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt5_wellFormed params shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti params shape arities) (287 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hbudget : (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
      2 ^ logMaxHeight params.logBlowup shape ≤ 2 ^ 32 := by
    calc (tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) *
          2 ^ logMaxHeight params.logBlowup shape
        ≤ 32 * 2 ^ 27 := Nat.mul_le_mul hk (Nat.pow_le_pow_right two_pos hmax)
      _ = 2 ^ 32 := by decide
  exact rbrSound_pcsTensorMulti_v7_lb4_of_budget params shape arities hbl hlfp hqn hqpow
    (hmax.trans (by decide)) hpos hsum_eq hk hbudget

/-- **Pinned-shape multi-arity tensor PCS `RbrSound` for Pure `v7` `lb = 4`**
(`logBlowup = 4`, `8 ≤ logFinalPolyLen`, `130 ≤ numQueries` — covering both EP-1 `q = 136`
and inner `q ≥ 142` — `queryPowBits = 28`, `0 < maxLogArity` — covering `mla = 3` and `mla = 4` —
`θ = 287 / 1024`, error `(3 / 4) / 2 ^ 261`), for every shard accepted by the pinned verifier
(`SupportedP starkModel sys v`) when `sys.maxLogDegree ≤ 23`. -/
theorem rbrSound_pcsTensorPMulti_v7_inner_lb4 {D : Type} (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt5 D Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (287 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 261 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty_inner hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 27 := by
    have h1 := hs.height
    omega
  exact rbrSound_pcsTensorMulti_v7_lb4_full sys.fri (v.pshape starkModel sys)
    (scheduleOfShape sys.fri (v.pshape starkModel sys)) hbl hlfp hqn hqpow hmax
    (scheduleOfShape_pos hcap) hsum_eq hs.cap

/-- **Pinned-shape multi-arity tensor PCS `RbrSound` for Protocol `v7` Endpoint 1 (`q = 136`)**
(`v7Ep1Q136MultiFriParams`, `θ = 287 / 1024`, error `(3 / 4) / 2 ^ 261`), for every shard
accepted by the pinned verifier (`SupportedP starkModel sys v`) when `sys.maxLogDegree ≤ 23`. -/
theorem rbrSound_pcsTensorPMulti_v7_ep1_q136 {D : Type} (sys : System Goldilocks D)
    (hfri : sys.fri = v7Ep1Q136MultiFriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt5 D Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (287 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 261 :=
  rbrSound_pcsTensorPMulti_v7_inner_lb4 sys
    (by rw [hfri]; rfl) (by rw [hfri]; decide) (by rw [hfri]; decide) (by rw [hfri]; rfl)
    hdeg hcap v hs

end MultiPcsV7Lb4

/-! ## 4. Classical ROM Incremental-Sponge Multi-Arity Pinned Batch STARK Soundness -/

section PinnedMultiStarkInner

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

set_option maxRecDepth 4000 in
/-- **Classical ROM incremental-sponge multi-arity pinned batch STARK soundness for Pure `v7`
inner `lb = 3`** (`logBlowup = 3`, `174 ≤ numQueries`, `queryPowBits = 28`, `0 < maxLogArity`,
`θ = 401 / 1024`, `L = 10`, `sys.maxLogDegree ≤ 25`) over `GoldilocksExt5` and any digest `D`,
with per-query error `(3 / 4) / 2 ^ 261`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb3 (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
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
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (401 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 261) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (401 / 1024) B
    hcap hplain Fp5Model.two_ne_zero hmainW hfixed hheightOk hN (Fp5Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 10) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_v7_inner_lb3 sys hbl hqn hqpow hdeg hcap v hs)
    (roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

/-- **Pure `v7` inner `lb = 3` multi-arity over 64-byte `Digest64`, literal 261-bit classical
ROM bound**: `≤ M / 2 ^ 261` for all `6 * M ≤ 2 ^ 251`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb3_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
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
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (401 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 := by
  refine (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb3 B s₀ sys hbl hqn
    hqpow hdeg hcap hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hcommit
    hquery hwidth hadv attempt).trans ?_
  have hcol := digest64_sponge_collision_le_quarter_261 hQ
  set M : ℝ := ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ)
  calc M * ((3 / 4 : ℝ) / 2 ^ 261) + 3 * M ^ 2 / (2 * Fintype.card Digest64)
      ≤ M * ((3 / 4 : ℝ) / 2 ^ 261) + M / (4 * 2 ^ 261) := add_le_add le_rfl hcol
    _ = M / 2 ^ 261 := by generalize (2 : ℝ) ^ 261 = T; ring

set_option maxRecDepth 4000 in
/-- **Classical ROM incremental-sponge multi-arity pinned batch STARK soundness for Pure `v7`
`lb = 4`** (`logBlowup = 4`, `8 ≤ logFinalPolyLen`, `130 ≤ numQueries`, `queryPowBits = 28`,
`0 < maxLogArity`, `θ = 287 / 1024`, `L = 14`, `sys.maxLogDegree ≤ 23`) over `GoldilocksExt5`
and any digest `D`, with per-query error `(3 / 4) / 2 ^ 261`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb4 (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt5 D Fp5Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt5 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt5 D Fp5Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (287 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 261) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (287 / 1024) B
    hcap hplain Fp5Model.two_ne_zero hmainW hfixed hheightOk hN (Fp5Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 14) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_v7_inner_lb4 sys hbl hlfp hqn hqpow hdeg hcap v hs)
    (roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

/-- **Pure `v7` inner `lb = 4` multi-arity over 64-byte `Digest64`, literal 261-bit classical
ROM bound**: `≤ M / 2 ^ 261` for all `6 * M ≤ 2 ^ 251`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb4_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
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
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (287 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 := by
  refine (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb4 B s₀ sys hbl hlfp
    hqn hqpow hdeg hcap hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots
    hcommit hquery hwidth hadv attempt).trans ?_
  have hcol := digest64_sponge_collision_le_quarter_261 hQ
  set M : ℝ := ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ)
  calc M * ((3 / 4 : ℝ) / 2 ^ 261) + 3 * M ^ 2 / (2 * Fintype.card Digest64)
      ≤ M * ((3 / 4 : ℝ) / 2 ^ 261) + M / (4 * 2 ^ 261) := add_le_add le_rfl hcol
    _ = M / 2 ^ 261 := by generalize (2 : ℝ) ^ 261 = T; ring

/-- **Protocol `v7` Endpoint 1 (`v7Ep1Q136MultiFriParams`, `q = 136`, `mla = 3`) over 64-byte
`Digest64`, literal 261-bit classical ROM bound**: `≤ M / 2 ^ 261` for all `6 * M ≤ 2 ^ 251`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1_q136_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64) (hfri : sys.fri = v7Ep1Q136MultiFriParams)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 251)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt5 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (287 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 :=
  soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_inner_lb4_digest64 B s₀ sys
    (by rw [hfri]; rfl) (by rw [hfri]; decide) (by rw [hfri]; decide) (by rw [hfri]; rfl)
    hdeg (by rw [hfri]; decide) hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [v7Ep1Q136MultiFriParams]; omega) hwidth hadv hQ attempt

end PinnedMultiStarkInner

/-! ## 5. Direct QROM-Q1 128-Bit Post-Quantum Soundness Bridges -/

section QromBridgeInnerMulti

/-- Transcript-indexed state function of the Pure `v7` inner `lb = 3` multi-arity pinned batch
STARK IOP (`sdoomedPinnedL` with `pinPcsMulti` at `θ = 401 / 1024`). -/
def sdoomedPinnedMultiV7InnerLb3 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (i : ℕ)
    (t : Transcript (IMsg Goldilocks GoldilocksExt5 D Fp5Model)
      (fun _ => UTensorAns Fp5Model fslots slots width) i) : Prop :=
  sdoomedPinnedL starkModel sys V (401 / 1024) B
    (pinPcsMulti starkModel sys (401 / 1024)) (transcriptMsgs t) (transcriptChals t)

/-- The empty Pure `v7` inner `lb = 3` multi-arity pinned transcript is doomed. -/
theorem sdoomedPinnedMultiV7InnerLb3_nil {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds) :
    sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
      sys V B 0 .nil :=
  sdoomedPinnedL_nil

/-- Transcript-indexed state function of the Pure `v7` `lb = 4` multi-arity pinned batch
STARK IOP (`θ = 287 / 1024`; definitionally equal to `sdoomedPinnedMultiV7Ep1`). -/
abbrev sdoomedPinnedMultiV7Lb4 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (i : ℕ)
    (t : Transcript (IMsg Goldilocks GoldilocksExt5 D Fp5Model)
      (fun _ => UTensorAns Fp5Model fslots slots width) i) : Prop :=
  sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width) sys V B i t

/-- The empty Pure `v7` `lb = 4` multi-arity pinned transcript is doomed. -/
theorem sdoomedPinnedMultiV7Lb4_nil {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds) :
    sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
      sys V B 0 .nil :=
  sdoomedPinnedL_nil

/-! ### 5.1 Inner `lb = 3` Multi-Arity (`mla ∈ {3, 4}`, `lfp = 8`, `q ≥ 187`, `qpow = 28`) -/

/-- **Full Pinned Multi-Arity Batch STARK IOP `RbrSound` at `(3 / 4) / 2 ^ 261`** over
`GoldilocksExt5` for Pure `v7` inner `lb = 3` (`logBlowup = 3`, `174 ≤ numQueries` — including
`q ≥ 187` — `queryPowBits = 28`, `0 < maxLogArity` — covering `mla = 3` and `mla = 4` —
`θ = 401 / 1024`, `L = 10`, `sys.maxLogDegree ≤ 25`). -/
theorem rbrSound_sdoomedPinnedMulti_v7_inner_lb3 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hstep : PinPcsStep (pinPcsMulti (fslots := fslots) (slots := slots) (width := width)
      starkModel sys (401 / 1024)) ((3 / 4 : ℝ) / 2 ^ 261) :=
    pinPcsStep_multi hcap (by positivity) hfslots hslots hwidth hcommit hquery
      (fun v hs => rbrSound_pcsTensorPMulti_v7_inner_lb3 sys hbl hqn hqpow hdeg hcap v hs)
  intro i _ t m hd
  have hlen : (transcriptChals t).length = (transcriptMsgs t).length := by
    rw [length_transcriptChals_inner, length_transcriptMsgs_inner]
  refine (fractionLE_sdoomedPinnedL (by positivity) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 10) (by rw [hbl]; norm_num) hfslots hstep hlen m hd).mono_right ?_
  exact roundErrP_v7_le_261 sys B hC hZ hβ hγ hpin (transcriptMsgs t).length

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for Pure `v7` Inner
`lb = 3` Multi-Arity** (covering `mla = 3` 8-ary, `mla = 4` 16-ary, and any `0 < maxLogArity`;
`q ≥ 174`, in particular `CDHZ25` `q ≥ 187`, `lfp = 8`, `qpow = 28`, `sys.maxLogDegree ≤ 25`):
proves `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2` for all
`Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_inner_lb3_multi_128 {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb3 sys V B hbl hqn hqpow hdeg hcap hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional sub-unit QROM-Q1 corollary for Pure `v7` inner `lb = 3` multi-arity at
`Q + Nv ≤ 2 ^ 128`: `measProb Forge (runAlg alg (Q + Nv)) < 1`. -/
theorem qrom_soundness_v7_inner_lb3_multi_128_sub_one {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 :=
  v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb3 sys V B hbl hqn hqpow hdeg hcap hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional quadratic advantage decay for Pure `v7` inner `lb = 3` multi-arity:
for all `s ≤ 128` and `Q + Nv ≤ 2 ^ (128 - s)`, `measProb Forge ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_soundness_v7_inner_lb3_multi_128_decay {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 3) (hqn : 174 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 28) (hdeg : sys.maxLogDegree ≤ 25)
    (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s'.2 ∨
      DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb3 sys V B hbl hqn hqpow hdeg hcap hC hZ hβ hγ hpin
      hfslots hslots hcommit hquery hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for the Standalone
Multi-Arity Tensor PCS (`v7InnerLb3MultiFriParams mla`, `θ = 401 / 1024`) over
`GoldilocksExt5` + `Digest64`.** -/
theorem qrom_pcs_soundness_v7_inner_lb3_multi_128 (mla : ℕ) (shape : ClaimShape) (arities : List ℕ)
    (hmax : logMaxHeight (v7InnerLb3MultiFriParams mla).logBlowup shape ≤ 28)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + (v7InnerLb3MultiFriParams mla).logFinalHeight =
      logMaxHeight (v7InnerLb3MultiFriParams mla).logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight (v7InnerLb3MultiFriParams mla).logBlowup shape) ≤
      32)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] :
    let params := v7InnerLb3MultiFriParams mla
    let wf := goldilocksExt5_wellFormed params shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by dsimp only [params]; omega
    let P := modelParamsMulti goldilocksExt5_fieldModel params shape arities wf hpos hsum
    ∀ (decodeChal : X → Option (Σ i,
        Transcript (PcsRbr.Msg Fp5Model P.numClaims)
          (GrindChal (powBitsMulti params arities)
            (ChalTensorMulti P.ldt (maxWidth shape)
              (maxOpeningsPerHeight params.logBlowup shape) P.queries)) i ×
        PcsRbr.Msg Fp5Model P.numClaims))
      (extractChal : ∀ i, Y →
        GrindChal (powBitsMulti params arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight params.logBlowup shape) P.queries) i),
      (∀ i
        (p : GrindChal (powBitsMulti params arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight params.logBlowup shape) P.queries) i → Prop) (e : ℝ),
        FractionLE p e → FractionLE (fun y => p (extractChal i y)) e) →
      ∀ (obs : X → Y → Option Digest64),
      (∀ (x : X) (z : Digest64),
        FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ))) →
      ∀ {V_u : X → Y → QState W → QState W}, (∀ x u, IsUnitary (V_u x u)) →
      ∀ (alg : QQueryAlgorithm (X × W) X Y),
      (∀ k, alg.oracleU k = compressedOracle V_u) →
      ∀ {Q Nv : ℕ}, Q + Nv ≤ 2 ^ 128 →
      ∀ (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge],
      (∀ s, Forge s →
        DbHasFlip (P.rounds + 2)
          (grindDoomed (powBitsMulti params arities)
            (PcsRbr.doomedTensorMulti P.ldt P.shift
              (tensorCoordMulti params shape arities) (401 / 1024) P.queries))
          decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2) →
      measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  intro params wf hsum P decodeChal extractChal hExtract obs hObs V_u hV alg hO Q Nv hN Forge _
    hForge
  exact v7_compressed_oracle_128bit_pq
    (rbrSound_pcsTensorMulti_v7_inner_lb3_full params shape arities rfl
      (by dsimp only [params, v7InnerLb3MultiFriParams]; decide) rfl
      hmax hpos hsum_eq hk)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Concrete preset specialization of `rbrSound_sdoomedPinnedMulti_v7_inner_lb3` for
`v7InnerLb3MultiFriParams mla` (for any `1 ≤ mla`, in particular `mla = 3` and `mla = 4`). -/
theorem rbrSound_sdoomedPinnedMulti_v7_inner_lb3_preset {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb3MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 188 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) :=
  rbrSound_sdoomedPinnedMulti_v7_inner_lb3 sys V B
    (by rw [hfri]; rfl) (by rw [hfri]; dsimp only [v7InnerLb3MultiFriParams]; decide)
    (by rw [hfri]; rfl) hdeg (by rw [hfri]; exact hmla) hC hZ hβ hγ hpin hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [v7InnerLb3MultiFriParams]; omega) hwidth r

/-- Concrete preset specialization of `qrom_soundness_v7_inner_lb3_multi_128` for
`v7InnerLb3MultiFriParams mla` (for any `1 ≤ mla`, covering `mla = 3` and `mla = 4`). -/
theorem qrom_soundness_v7_inner_lb3_preset_128 {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb3MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 188 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb3_preset sys V B mla hmla hfri hdeg
      hC hZ hβ hγ hpin hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Sub-unit preset corollary for `v7InnerLb3MultiFriParams mla` at `Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_inner_lb3_preset_128_sub_one {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb3MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 188 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 :=
  v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb3_preset sys V B mla hmla hfri hdeg
      hC hZ hβ hγ hpin hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Quadratic advantage decay preset corollary for `v7InnerLb3MultiFriParams mla`. -/
theorem qrom_soundness_v7_inner_lb3_preset_128_decay {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb3MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 188 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s'.2 ∨
      DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb3_preset sys V B mla hmla hfri hdeg
      hC hZ hβ hγ hpin hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-! ### 5.2 Inner `lb = 4` Multi-Arity (`mla ∈ {3, 4}`, `lfp = 8`, `q ≥ 142`, `qpow = 28`) -/

/-- **Full Pinned Multi-Arity Batch STARK IOP `RbrSound` at `(3 / 4) / 2 ^ 261`** over
`GoldilocksExt5` for Pure `v7` `lb = 4` (`logBlowup = 4`, `8 ≤ logFinalPolyLen`,
`130 ≤ numQueries` — covering both EP-1 `q = 136` and inner `q ≥ 142` — `queryPowBits = 28`,
`0 < maxLogArity` — covering `mla = 3` and `mla = 4` — `θ = 287 / 1024`, `L = 14`,
`sys.maxLogDegree ≤ 23`). -/
theorem rbrSound_sdoomedPinnedMulti_v7_inner_lb4 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hstep : PinPcsStep (pinPcsMulti (fslots := fslots) (slots := slots) (width := width)
      starkModel sys (287 / 1024)) ((3 / 4 : ℝ) / 2 ^ 261) :=
    pinPcsStep_multi hcap (by positivity) hfslots hslots hwidth hcommit hquery
      (fun v hs => rbrSound_pcsTensorPMulti_v7_inner_lb4 sys hbl hlfp hqn hqpow hdeg hcap v hs)
  intro i _ t m hd
  have hlen : (transcriptChals t).length = (transcriptMsgs t).length := by
    rw [length_transcriptChals_inner, length_transcriptMsgs_inner]
  refine (fractionLE_sdoomedPinnedL (by positivity) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 14) (by rw [hbl]; norm_num) hfslots hstep hlen m hd).mono_right ?_
  exact roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin (transcriptMsgs t).length

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for Pure `v7` Inner
`lb = 4` Multi-Arity** (covering `mla = 3` 8-ary, `mla = 4` 16-ary, and any `0 < maxLogArity`;
`8 ≤ lfp`, `130 ≤ q` including `q ≥ 142`, `qpow = 28`, `sys.maxLogDegree ≤ 23`):
proves `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2` for all
`Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_inner_lb4_multi_128 {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb4 sys V B hbl hlfp hqn hqpow hdeg hcap
      hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional sub-unit QROM-Q1 corollary for Pure `v7` inner `lb = 4` multi-arity at
`Q + Nv ≤ 2 ^ 128`: `measProb Forge (runAlg alg (Q + Nv)) < 1`. -/
theorem qrom_soundness_v7_inner_lb4_multi_128_sub_one {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 :=
  v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb4 sys V B hbl hlfp hqn hqpow hdeg hcap
      hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional quadratic advantage decay for Pure `v7` inner `lb = 4` multi-arity:
for all `s ≤ 128` and `Q + Nv ≤ 2 ^ (128 - s)`, `measProb Forge ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_soundness_v7_inner_lb4_multi_128_decay {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hbl : sys.fri.logBlowup = 4) (hlfp : 8 ≤ sys.fri.logFinalPolyLen)
    (hqn : 130 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 28)
    (hdeg : sys.maxLogDegree ≤ 23) (hcap : 0 < sys.fri.maxLogArity)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s'.2 ∨
      DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb4 sys V B hbl hlfp hqn hqpow hdeg hcap
      hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for the Standalone
Multi-Arity Tensor PCS (`v7InnerLb4MultiFriParams mla`, `θ = 287 / 1024`) over
`GoldilocksExt5` + `Digest64`.** -/
theorem qrom_pcs_soundness_v7_inner_lb4_multi_128 (mla : ℕ) (shape : ClaimShape) (arities : List ℕ)
    (hmax : logMaxHeight (v7InnerLb4MultiFriParams mla).logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + (v7InnerLb4MultiFriParams mla).logFinalHeight =
      logMaxHeight (v7InnerLb4MultiFriParams mla).logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight (v7InnerLb4MultiFriParams mla).logBlowup shape) ≤
      32)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] :
    let params := v7InnerLb4MultiFriParams mla
    let wf := goldilocksExt5_wellFormed params shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by dsimp only [params]; omega
    let P := modelParamsMulti goldilocksExt5_fieldModel params shape arities wf hpos hsum
    ∀ (decodeChal : X → Option (Σ i,
        Transcript (PcsRbr.Msg Fp5Model P.numClaims)
          (GrindChal (powBitsMulti params arities)
            (ChalTensorMulti P.ldt (maxWidth shape)
              (maxOpeningsPerHeight params.logBlowup shape) P.queries)) i ×
        PcsRbr.Msg Fp5Model P.numClaims))
      (extractChal : ∀ i, Y →
        GrindChal (powBitsMulti params arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight params.logBlowup shape) P.queries) i),
      (∀ i
        (p : GrindChal (powBitsMulti params arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight params.logBlowup shape) P.queries) i → Prop) (e : ℝ),
        FractionLE p e → FractionLE (fun y => p (extractChal i y)) e) →
      ∀ (obs : X → Y → Option Digest64),
      (∀ (x : X) (z : Digest64),
        FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ))) →
      ∀ {V_u : X → Y → QState W → QState W}, (∀ x u, IsUnitary (V_u x u)) →
      ∀ (alg : QQueryAlgorithm (X × W) X Y),
      (∀ k, alg.oracleU k = compressedOracle V_u) →
      ∀ {Q Nv : ℕ}, Q + Nv ≤ 2 ^ 128 →
      ∀ (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge],
      (∀ s, Forge s →
        DbHasFlip (P.rounds + 2)
          (grindDoomed (powBitsMulti params arities)
            (PcsRbr.doomedTensorMulti P.ldt P.shift
              (tensorCoordMulti params shape arities) (287 / 1024) P.queries))
          decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2) →
      measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  intro params wf hsum P decodeChal extractChal hExtract obs hObs V_u hV alg hO Q Nv hN Forge _
    hForge
  exact v7_compressed_oracle_128bit_pq
    (rbrSound_pcsTensorMulti_v7_lb4_full params shape arities rfl
      (by dsimp only [params, v7InnerLb4MultiFriParams]; decide)
      (by dsimp only [params, v7InnerLb4MultiFriParams]; decide) rfl
      hmax hpos hsum_eq hk)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Concrete preset specialization of `rbrSound_sdoomedPinnedMulti_v7_inner_lb4` for
`v7InnerLb4MultiFriParams mla` (for any `1 ≤ mla`, in particular `mla = 3` and `mla = 4`). -/
theorem rbrSound_sdoomedPinnedMulti_v7_inner_lb4_preset {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb4MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 143 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) :=
  rbrSound_sdoomedPinnedMulti_v7_inner_lb4 sys V B
    (by rw [hfri]; rfl) (by rw [hfri]; dsimp only [v7InnerLb4MultiFriParams]; decide)
    (by rw [hfri]; dsimp only [v7InnerLb4MultiFriParams]; decide) (by rw [hfri]; rfl) hdeg
    (by rw [hfri]; exact hmla) hC hZ hβ hγ hpin hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [v7InnerLb4MultiFriParams]; omega) hwidth r

/-- Concrete preset specialization of `qrom_soundness_v7_inner_lb4_multi_128` for
`v7InnerLb4MultiFriParams mla` (for any `1 ≤ mla`, covering `mla = 3` and `mla = 4`). -/
theorem qrom_soundness_v7_inner_lb4_preset_128 {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb4MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 143 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb4_preset sys V B mla hmla hfri hdeg
      hC hZ hβ hγ hpin hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Sub-unit preset corollary for `v7InnerLb4MultiFriParams mla` at `Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_inner_lb4_preset_128_sub_one {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb4MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 143 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 :=
  v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb4_preset sys V B mla hmla hfri hdeg
      hC hZ hβ hγ hpin hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Quadratic advantage decay preset corollary for `v7InnerLb4MultiFriParams mla`. -/
theorem qrom_soundness_v7_inner_lb4_preset_128_decay {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (mla : ℕ) (hmla : 1 ≤ mla) (hfri : sys.fri = v7InnerLb4MultiFriParams mla)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 143 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s'.2 ∨
      DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    (rbrSound_sdoomedPinnedMulti_v7_inner_lb4_preset sys V B mla hmla hfri hdeg
      hC hZ hβ hγ hpin hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-! ### 5.3 Endpoint 1 `q = 136, mla = 3, lb = 4, lfp = 8` (`v7Ep1Q136MultiFriParams`) -/

/-- **Full Pinned Multi-Arity Batch STARK IOP `RbrSound` at `(3 / 4) / 2 ^ 261`** over
`GoldilocksExt5` for Protocol `v7` Endpoint 1 `q = 136` (`v7Ep1Q136MultiFriParams`,
`θ = 287 / 1024`, `L = 14`, `sys.maxLogDegree ≤ 23`). -/
theorem rbrSound_sdoomedPinnedMulti_v7_ep1_q136 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (hfri : sys.fri = v7Ep1Q136MultiFriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) :=
  rbrSound_sdoomedPinnedMulti_v7_inner_lb4 sys V B
    (by rw [hfri]; rfl) (by rw [hfri]; decide) (by rw [hfri]; decide) (by rw [hfri]; rfl)
    hdeg (by rw [hfri]; decide) hC hZ hβ hγ hpin hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [v7Ep1Q136MultiFriParams]; omega) hwidth r

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for Protocol `v7`
Endpoint 1 (`v7Ep1Q136MultiFriParams`, `lb = 4, lfp = 8, mla = 3, q = 136, qpow = 28`)**:
proves `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2` for all
`Q + Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_ep1_q136_128 {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hfri : sys.fri = v7Ep1Q136MultiFriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    (rbrSound_sdoomedPinnedMulti_v7_ep1_q136 sys V B hfri hdeg hC hZ hβ hγ hpin
      hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional sub-unit QROM-Q1 corollary for Protocol `v7` Endpoint 1 (`q = 136`) at
`Q + Nv ≤ 2 ^ 128`: `measProb Forge (runAlg alg (Q + Nv)) < 1`. -/
theorem qrom_soundness_v7_ep1_q136_128_sub_one {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hfri : sys.fri = v7Ep1Q136MultiFriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 :=
  v7_compressed_oracle_128bit_pq_sub_one
    (rbrSound_sdoomedPinnedMulti_v7_ep1_q136 sys V B hfri hdeg hC hZ hβ hγ hpin
      hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional quadratic advantage decay for Protocol `v7` Endpoint 1 (`q = 136`):
for all `s ≤ 128` and `Q + Nv ≤ 2 ^ (128 - s)`, `measProb Forge ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_soundness_v7_ep1_q136_128_decay {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hfri : sys.fri = v7Ep1Q136MultiFriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s'.2 ∨
      DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    (rbrSound_sdoomedPinnedMulti_v7_ep1_q136 sys V B hfri hdeg hC hZ hβ hγ hpin
      hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for the Standalone
Multi-Arity Tensor PCS (`v7Ep1Q136MultiFriParams`, `θ = 287 / 1024`) over
`GoldilocksExt5` + `Digest64`.** -/
theorem qrom_pcs_soundness_v7_ep1_q136_128 (shape : ClaimShape) (arities : List ℕ)
    (hmax : logMaxHeight v7Ep1Q136MultiFriParams.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + v7Ep1Q136MultiFriParams.logFinalHeight =
      logMaxHeight v7Ep1Q136MultiFriParams.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight v7Ep1Q136MultiFriParams.logBlowup shape) ≤ 32)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] :
    let wf := goldilocksExt5_wellFormed v7Ep1Q136MultiFriParams shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight v7Ep1Q136MultiFriParams.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel v7Ep1Q136MultiFriParams shape arities wf
      hpos hsum
    ∀ (decodeChal : X → Option (Σ i,
        Transcript (PcsRbr.Msg Fp5Model P.numClaims)
          (GrindChal (powBitsMulti v7Ep1Q136MultiFriParams arities)
            (ChalTensorMulti P.ldt (maxWidth shape)
              (maxOpeningsPerHeight v7Ep1Q136MultiFriParams.logBlowup shape) P.queries)) i ×
        PcsRbr.Msg Fp5Model P.numClaims))
      (extractChal : ∀ i, Y →
        GrindChal (powBitsMulti v7Ep1Q136MultiFriParams arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight v7Ep1Q136MultiFriParams.logBlowup shape) P.queries) i),
      (∀ i
        (p : GrindChal (powBitsMulti v7Ep1Q136MultiFriParams arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight v7Ep1Q136MultiFriParams.logBlowup shape) P.queries) i → Prop)
        (e : ℝ),
        FractionLE p e → FractionLE (fun y => p (extractChal i y)) e) →
      ∀ (obs : X → Y → Option Digest64),
      (∀ (x : X) (z : Digest64),
        FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ))) →
      ∀ {V_u : X → Y → QState W → QState W}, (∀ x u, IsUnitary (V_u x u)) →
      ∀ (alg : QQueryAlgorithm (X × W) X Y),
      (∀ k, alg.oracleU k = compressedOracle V_u) →
      ∀ {Q Nv : ℕ}, Q + Nv ≤ 2 ^ 128 →
      ∀ (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge],
      (∀ s, Forge s →
        DbHasFlip (P.rounds + 2)
          (grindDoomed (powBitsMulti v7Ep1Q136MultiFriParams arities)
            (PcsRbr.doomedTensorMulti P.ldt P.shift
              (tensorCoordMulti v7Ep1Q136MultiFriParams shape arities) (287 / 1024) P.queries))
          decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2) →
      measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  intro wf hsum P decodeChal extractChal hExtract obs hObs V_u hV alg hO Q Nv hN Forge _ hForge
  exact v7_compressed_oracle_128bit_pq
    (rbrSound_pcsTensorMulti_v7_lb4_full v7Ep1Q136MultiFriParams shape arities rfl (by decide)
      (by decide) rfl hmax hpos hsum_eq hk)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

end QromBridgeInnerMulti

/-! ## 6. Mechanically Pinned Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

section AxiomAudit

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorMulti_v7_inner_lb3_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorMulti_v7_inner_lb3_full

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorPMulti_v7_inner_lb3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorPMulti_v7_inner_lb3

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb3

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128_decay

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_preset_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_preset_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorMulti_v7_lb4_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorMulti_v7_lb4_full

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorPMulti_v7_inner_lb4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorPMulti_v7_inner_lb4

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb4

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128_decay

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_preset_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_preset_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorPMulti_v7_ep1_q136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_pcsTensorPMulti_v7_ep1_q136

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_ep1_q136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_ep1_q136

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128_decay

end AxiomAudit

end Cryptix.CertiFRI.P3.GoldilocksExt5
