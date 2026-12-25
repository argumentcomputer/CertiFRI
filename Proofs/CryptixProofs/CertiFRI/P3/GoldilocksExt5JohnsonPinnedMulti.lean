import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.Exec.SoundnessSponge
import CryptixProofs.CertiFRI.Exec.MultiArity.StarkState
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch
import CryptixProofs.CertiFRI.Qrom.BcsLiftInterface
import CryptixProofs.CertiFRI.Qrom.CompressedOracle

/-!
# Protocol `v7` Endpoint 1 (8-Ary Multi-Arity) Pinned-Batch Johnson + 128-Bit QROM-Q1 Soundness

Concrete instantiation of the variable-arity pinned batch STARK verifier
(`verifyBatchTensorMultiArityPinned`, `Exec/Stark/SoundnessPinnedBatch.lean`) over
`GoldilocksExt5` (`Fp5Model`, `|Fp5Model| = Goldilocks.order ^ 5 ≈ 2 ^ 320`) and
`Digest64` (`|Digest64| = 2 ^ 512`), with per-round RBR error `(3 / 4) / 2 ^ 261`,
at the Protocol `v7` Endpoint 1 (8-ary folding) parameters:

* `v7Ep1FriParams`: `logBlowup = 4` (blowup `16`, rate `ρ = 1 / 16`), `logFinalPolyLen = 8`,
  `maxLogArity = 3` (2/4/8-ary folding), `numQueries = 130`, `commitPowBits = 0`,
  `queryPowBits = 28`; agreement threshold `θ = 287 / 1024`, Johnson list bound `L = 14`.
* Unconditional `CurveListCA` over `Fp5Model` (`curveListCA_fp5_multi`) with zero extra
  hypotheses: `gsDegY ^ 5 ≤ curveListThreshold < G.card ≤ p ^ 5` forces `gsDegY < p`.
* Sharpened `d ≥ 256` (`logFinalPolyLen = 8`) Guruswami–Sudan ratio bound (`Rmax = 8`,
  `Lmax = 36`, `curveListRatioBound 16 8 36 = 1227006792`), certifying:
  - `rbrSound_pcsTensorMulti_v7_ep1_of_budget` for every `(H, K)` with `H ≤ 32`, `K ≤ 32`,
    and `K * 2 ^ H ≤ 2 ^ 32`;
  - `rbrSound_pcsTensorMulti_v7_ep1_full` for every `logMaxHeight ≤ 27` (up to `2 ^ 23 ≈ 8.4M`
    trace rows per shard) at full runtime tensor cap `kCol + kOpen ≤ 32`;
  - `rbrSound_pcsTensorPMulti_v7_ep1` for every shard accepted by the pinned verifier
    (`SupportedP starkModel sys v`) when `sys.maxLogDegree ≤ 23`.
* `roundErrP_v7_ep1_le_261`: every round error of `roundErrP starkModel sys B 14 ((3 / 4) / 2 ^ 261)`
  is at most `(3 / 4) / 2 ^ 261` under the 5 exact integer hypotheses at `2 ^ 261`.
* `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1` & `_digest64`: classical ROM
  incremental-sponge (`c = 3 / 2`) soundness for `verifyBatchTensorMultiArityPinned`, yielding
  the literal `≤ N / 2 ^ 261` bound over `Digest64` for all `3 * N ≤ 2 ^ 250`.
* **Direct QROM-Q1 128-bit Post-Quantum Soundness Bridge**:
  - `rbrSound_sdoomedPinnedMulti_v7_ep1`: full pinned multi-arity batch STARK IOP `RbrSound`
    at `(3 / 4) / 2 ^ 261`;
  - `qrom_soundness_v7_ep1_128`, `_sub_one`, `_decay`: unconditional Zhandry compressed-oracle
    QROM-Q1 128-bit PQ soundness via `Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq`, proving
    `≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2` (and `< 1` at `2 ^ 128`, and `≤ 1 / 2 ^ (2 * s)` at
    `2 ^ (128 - s)`);
  - `qrom_pcs_soundness_v7_ep1_128`: unconditional QROM-Q1 128-bit PQ soundness for the
    standalone multi-arity tensor PCS;
  - `qrom_soundness_v7_ep1_128_of_model`, `_sub_one`, `_decay`: Tier-1 parametric lifting
    bridge via `Cryptix.CertiFRI.Qrom.qrom_bcs_soundness_of_model`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt5

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.Qrom

/-! ## 1. Protocol `v7` Endpoint 1 Parameters, Unconditional `CurveListCA Fp5Model`, & Arithmetic -/

/-- Protocol `v7` Endpoint 1 (8-ary multi-arity) FRI parameters:
blowup `16` (`logBlowup = 4`, rate `ρ = 1 / 16`), `logFinalPolyLen = 8`,
8-ary folding (`maxLogArity = 3`), `130` queries, `commitPowBits = 0`, `queryPowBits = 28`. -/
def v7Ep1FriParams : FriParams where
  logBlowup := 4
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 130
  commitPowBits := 0
  queryPowBits := 28

section CurveListFp5

/-- `Fp5Model` has prime characteristic `Goldilocks.order = 2^64 - 2^32 + 1`. -/
private theorem charP_fp5Model_multi : CharP Fp5Model Goldilocks.order := by
  constructor
  intro n
  have hcast : (n : Fp5Model) = Fp5Model.embedHom (n : GoldilocksField) := by
    rw [map_natCast]
  rw [hcast, show (0 : Fp5Model) = Fp5Model.embedHom 0 from (map_zero _).symm,
    Fp5Model.embedHom_injective.eq_iff, ZMod.natCast_eq_zero_iff]

/-- **Unconditional `CurveListCA` over `Fp5Model` (ZERO extra hypotheses):**
since `gsDegY ^ 5 ≤ curveListThreshold < G.card ≤ Fintype.card Fp5Model = Goldilocks.order ^ 5`,
strict monotonicity of `n ↦ n ^ 5` forces `gsDegY < Goldilocks.order`. -/
private theorem curveListCA_fp5_multi :
    CurveListCA Fp5Model CurveListCAProof.curveListThreshold := by
  let _ : CharP Fp5Model Goldilocks.order := charP_fp5Model_multi
  refine CurveListCAProof.curveListCA_of_char_bound (p := Goldilocks.order)
    fun D d A m G _ hm hd hGcard => Or.inr ?_
  have h1 : CurveListCAProof.gsDegY D.card d A ^ 5 ≤
      CurveListCAProof.curveListThreshold D.card d A m :=
    CurveListCAProof.gsDegY_pow_five_le_curveListThreshold hm hd
  have h2 : G.card ≤ Goldilocks.order ^ 5 := by
    rw [← Fp5Model.card_fp5Model]
    exact Finset.card_le_univ G
  have hpow_lt : CurveListCAProof.gsDegY D.card d A ^ 5 < Goldilocks.order ^ 5 :=
    lt_of_lt_of_le (lt_of_le_of_lt h1 hGcard) h2
  by_contra hge
  have hle : Goldilocks.order ≤ CurveListCAProof.gsDegY D.card d A := Nat.le_of_not_lt hge
  exact absurd (Nat.pow_le_pow_left hle 5) (not_le_of_gt hpow_lt)

/-- Protocol `v7` Endpoint 1 query soundness inequality:
`(287 / 1024) ^ 130 / 2 ^ 28 ≤ (3 / 4) / 2 ^ 261`. -/
private theorem v7_ep1_query_le :
    ((287 : ℝ) / 1024) ^ 130 / (2 : ℝ) ^ 28 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have h10 : (287 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 82 := by norm_num
  have h130 : (287 : ℝ) ^ 130 ≤ (2 : ℝ) ^ 1066 := by
    calc (287 : ℝ) ^ 130 = ((287 : ℝ) ^ 10) ^ 13 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 82) ^ 13 := pow_le_pow_left₀ (by positivity) h10 13
      _ = (2 : ℝ) ^ 1066 := by rw [← pow_mul]
  have h1024 : (1024 : ℝ) ^ 130 = (2 : ℝ) ^ 1300 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul]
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

set_option maxRecDepth 4000 in
/-- Sharpened `d ≥ 256` curve-list coefficient bound for Protocol `v7` Endpoint 1
(`B = 16`, `θ = 287 / 1024`): every level with `d ≥ 256` (`logFinalPolyLen = 8`) has
`gsMult ≤ 8` and `gsDegY ≤ 36`, hence
`curveListCoeff (16 * d) d A ≤ curveListRatioBound 16 8 36 * d`. -/
private theorem curveListCoeff_v7_ep1_le {n d A : ℕ}
    (hd : 256 ≤ d) (hn : n = 16 * d)
    (hA_lo : 287 * n ≤ 1024 * A) (hA_hi : 1024 * (A - 1) < 287 * n)
    (hA_le : A ≤ n) (hA_pos : 1 ≤ A) :
    CurveListCAProof.curveListCoeff n d A ≤ curveListRatioBound 16 8 36 * d := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by rw [hn]; positivity
  unfold CurveListCAProof.curveListCoeff curveListRatioBound
  rw [ite_eq_right hd0, ite_eq_right hd1]
  set Δ : ℕ := 16 * 287 ^ 2 - 1024 ^ 2
  have hΔ_val : Δ = 269328 := by decide
  have hΔ_pos : 0 < Δ := by omega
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

end CurveListFp5

/-! ## 2. Multi-Arity Tensor PCS `RbrSound` (`v7Ep1FriParams`, `θ = 287 / 1024`, `(3 / 4) / 2 ^ 261`) -/

section MultiPcsV7Ep1

set_option maxRecDepth 4000 in
/-- **100% Unconditional Tier-2 Multi-Arity Johnson `RbrSound` for Protocol `v7` Endpoint 1**
(`v7Ep1FriParams`, `θ = 287 / 1024`, per-round error `(3 / 4) / 2 ^ 261`) for ANY valid
per-round folding schedule `arities` (covering 2/4/8-ary folding) and any shape with
`logMaxHeight ≤ 32`, `kCol + kOpen ≤ 32`, and `(kCol + kOpen) * 2 ^ logMaxHeight ≤ 2 ^ 32`. -/
theorem rbrSound_pcsTensorMulti_v7_ep1_of_budget (shape : ClaimShape) (arities : List ℕ)
    (hmax : logMaxHeight v7Ep1FriParams.logBlowup shape ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + v7Ep1FriParams.logFinalHeight =
      logMaxHeight v7Ep1FriParams.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape) ≤ 32)
    (hbudget : (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape)) *
        2 ^ logMaxHeight v7Ep1FriParams.logBlowup shape ≤ 2 ^ 32) :
    let wf := goldilocksExt5_wellFormed v7Ep1FriParams shape hmax
    let hsum : arities.sum ≤ logMaxHeight v7Ep1FriParams.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel v7Ep1FriParams shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti v7Ep1FriParams arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti v7Ep1FriParams shape arities) (287 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  intro wf hsum P
  set H := logMaxHeight v7Ep1FriParams.logBlowup shape
  set K := tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape)
  set Cd : ℕ := curveListRatioBound 16 8 36
  set cT : ℝ := ((Cd : ℝ) / 16) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hθ0 : (0 : ℝ) < (287 : ℝ) / 1024 := by norm_num
  have hθ1 : (287 : ℝ) / 1024 ≤ 1 := by norm_num
  have hgap : (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup < ((287 : ℝ) / 1024) ^ 2 := by
    dsimp only [v7Ep1FriParams]; norm_num
  have hcoeff_level : ∀ (c k : ℕ), c ≤ arities.sum → 2 ≤ k →
      CurveListCAProof.curveListThreshold (2 ^ (H - c))
        (2 ^ (arities.sum - c) * 2 ^ v7Ep1FriParams.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - c)⌉₊ k ≤
      (k - 1) * (Cd * (2 ^ (arities.sum - c) * 2 ^ v7Ep1FriParams.logFinalPolyLen)) := by
    intro c k hc hk2
    set nc : ℕ := 2 ^ (H - c)
    set dc : ℕ := 2 ^ (arities.sum - c) * 2 ^ v7Ep1FriParams.logFinalPolyLen
    set Ac : ℕ := ⌈((287 : ℝ) / 1024) * (nc : ℝ)⌉₊
    have hH_eq : H = arities.sum + 4 + 8 := by
      unfold FriParams.logFinalHeight at hsum_eq
      dsimp only [v7Ep1FriParams] at hsum_eq
      omega
    have hnc_eq : nc = 16 * dc := by
      dsimp only [nc, dc, v7Ep1FriParams]
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
      congr 1; omega
    have hdc_ge : 256 ≤ dc := by
      dsimp only [dc, v7Ep1FriParams]
      have h1 : 1 ≤ 2 ^ (arities.sum - c) := Nat.one_le_pow _ 2 two_pos
      calc 256 = 1 * 2 ^ 8 := by decide
        _ ≤ 2 ^ (arities.sum - c) * 2 ^ 8 := Nat.mul_le_mul_right _ h1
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
    have hnat2 := curveListCoeff_v7_ep1_le hdc_ge hnc_eq hAc_lo hAc_hi hAc_le hAc_pos
    have hnc_cast : ((nc : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by dsimp only [nc]; push_cast; rfl
    rw [← hnc_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ v7Ep1FriParams.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤ cT := by
    intro j _
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_le : 16 * (2 ^ (arities.sum - cumLogArity arities j) *
        2 ^ v7Ep1FriParams.logFinalPolyLen) ≤ 2 ^ H := by
      have hH_eq : H = arities.sum + 4 + 8 := by
        unfold FriParams.logFinalHeight at hsum_eq
        dsimp only [v7Ep1FriParams] at hsum_eq
        omega
      dsimp only [v7Ep1FriParams]
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ v7Ep1FriParams.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) *
          2 ^ v7Ep1FriParams.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (16 : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) *
        2 ^ v7Ep1FriParams.logFinalPolyLen : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (Cd : ℝ) * _ * 16 = (Cd : ℝ) * (16 * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hT_fold : ∀ i < arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ v7Ep1FriParams.logFinalPolyLen)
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
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ v7Ep1FriParams.logFinalPolyLen) =
        2 ^ (arities.sum - cumLogArity arities i) * 2 ^ v7Ep1FriParams.logFinalPolyLen := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hdj_le : 16 * (2 ^ (arities.sum - cumLogArity arities i) *
        2 ^ v7Ep1FriParams.logFinalPolyLen) ≤ 2 ^ H := by
      have hH_eq : H = arities.sum + 4 + 8 := by
        unfold FriParams.logFinalHeight at hsum_eq
        dsimp only [v7Ep1FriParams] at hsum_eq
        omega
      dsimp only [v7Ep1FriParams]
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hnat' : CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ v7Ep1FriParams.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) ≤
        Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ v7Ep1FriParams.logFinalPolyLen) := by
      rw [Nat.add_sub_cancel] at hnat
      calc _ ≤ 2 ^ arities.getD i 1 * (Cd * (2 ^ (arities.sum - cumLogArity arities (i + 1)) *
              2 ^ v7Ep1FriParams.logFinalPolyLen)) := hnat
        _ = Cd * (2 ^ arities.getD i 1 * (2 ^ (arities.sum - cumLogArity arities (i + 1)) *
              2 ^ v7Ep1FriParams.logFinalPolyLen)) := by ring
        _ = Cd * (2 ^ (arities.sum - cumLogArity arities i) *
              2 ^ v7Ep1FriParams.logFinalPolyLen) := by rw [hmd]
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ v7Ep1FriParams.logFinalPolyLen)
        ⌈((287 : ℝ) / 1024) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) *
          2 ^ v7Ep1FriParams.logFinalPolyLen : ℕ) : ℝ) := by exact_mod_cast hnat'
    have hBdj : (16 : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) *
        2 ^ v7Ep1FriParams.logFinalPolyLen : ℕ) : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hdj_le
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
  have hLJ' : (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
      (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
      ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤ 10 * (2 : ℝ) ^ H := by
    dsimp only [v7Ep1FriParams]
    rw [← mul_assoc]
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
  have hKM : (cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
        (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
      ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1) * (2 : ℝ) ^ K ≤
      Fintype.card Fp5Model := by
    rw [hcardK]
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    have hpowK : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ 32 := by
      exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hsum1 : cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + 16 * 11) / 16) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 16 * 11) / 16 = (Cd : ℝ) / 16 + 10 + 1 := by ring
      have hmulH : ((Cd : ℝ) / 16 + 10) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / 16 + 10) * (2 : ℝ) ^ 32 :=
        mul_le_mul_of_nonneg_left h2H32 (add_nonneg (div_nonneg hCd_nn (by norm_num)) (by norm_num))
      dsimp only [cT]
      rw [hdiv]
      linarith
    have hprod1 : (cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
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
      (cT + 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H)) / Fintype.card Fp5Model ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hcardK]
    have hcomb2 : cT + 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ H := by
      have h2LJ : 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
            (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
          ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤ 20 * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      dsimp only [cT]
      have hdiv : ((Cd : ℝ) + 16 * 20) / 16 = (Cd : ℝ) / 16 + 20 := by ring
      rw [hdiv, add_mul]
      linarith
    have hbud_r : (K : ℝ) * (2 : ℝ) ^ H ≤ (2 : ℝ) ^ 32 := by exact_mod_cast hbudget
    have hnum : (K : ℝ) *
        (cT + 2 * (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
            (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
          ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H)) ≤
        (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 := by
      calc _ ≤ (K : ℝ) * ((((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ H) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ = (((Cd : ℝ) + 16 * 20) / 16) * ((K : ℝ) * (2 : ℝ) ^ H) := by ring
        _ ≤ (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 :=
            mul_le_mul_of_nonneg_left hbud_r hcoeff20_nn
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hfrac
  have hεβ : (cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ v7Ep1FriParams.logBlowup)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H)) /
      Fintype.card Fp5Model / 2 ^ v7Ep1FriParams.commitPowBits ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    rw [hcardK]
    dsimp only [v7Ep1FriParams]
    rw [pow_zero, div_one]
    have hnum : cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ 4) /
          (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ 4)) *
        ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + 16 * 20) / 16) * (2 : ℝ) ^ 32 := by
      have hdiv : ((Cd : ℝ) + 16 * 20) / 16 = (Cd : ℝ) / 16 + 20 := by ring
      have h1 : cT + (((287 : ℝ) / 1024 - (1 / 2 : ℝ) ^ 4) /
            (((287 : ℝ) / 1024) ^ 2 - (1 / 2 : ℝ) ^ 4)) *
          ((1 - (287 : ℝ) / 1024) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / 16 + 20) * (2 : ℝ) ^ H := by
        dsimp only [cT]
        have hposH : (0 : ℝ) ≤ (2 : ℝ) ^ H := by positivity
        dsimp only [v7Ep1FriParams] at hLJ'
        linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H32
        (add_nonneg (div_nonneg hCd_nn (by norm_num)) (by norm_num)))
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hfrac
  have hq : ((287 : ℝ) / 1024) ^ v7Ep1FriParams.numQueries /
      2 ^ v7Ep1FriParams.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
    dsimp only [v7Ep1FriParams]
    exact v7_ep1_query_le
  exact rbrSound_pcsTensorMulti_johnson_log_of_curveListCA goldilocksExt5_fieldModel
    v7Ep1FriParams shape arities wf hpos hsum curveListCA_fp5_multi hsum_eq hθ0 hθ1 hgap
    hcT0 hT_batch hT_fold hKM hεα hεβ hq

/-- **100% Unconditional Tier-2 Multi-Arity Johnson `RbrSound` for Protocol `v7` Endpoint 1**
(`v7Ep1FriParams`, `θ = 287 / 1024`, per-round error `(3 / 4) / 2 ^ 261`) at the full
runtime tensor cap `kCol + kOpen ≤ 32` and `logMaxHeight ≤ 27` (up to `2 ^ 23 = 8,388,608`
trace rows per shard, `2 ^ 27` LDE domain points), for ALL valid 2/4/8-ary schedules `arities`. -/
theorem rbrSound_pcsTensorMulti_v7_ep1_full (shape : ClaimShape) (arities : List ℕ)
    (hmax : logMaxHeight v7Ep1FriParams.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + v7Ep1FriParams.logFinalHeight =
      logMaxHeight v7Ep1FriParams.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt5_wellFormed v7Ep1FriParams shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight v7Ep1FriParams.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel v7Ep1FriParams shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti v7Ep1FriParams arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti v7Ep1FriParams shape arities) (287 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hbudget : (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape)) *
      2 ^ logMaxHeight v7Ep1FriParams.logBlowup shape ≤ 2 ^ 32 := by
    calc (tensorNumChallenges (maxWidth shape) +
            tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape)) *
          2 ^ logMaxHeight v7Ep1FriParams.logBlowup shape
        ≤ 32 * 2 ^ 27 := Nat.mul_le_mul hk (Nat.pow_le_pow_right two_pos hmax)
      _ = 2 ^ 32 := by decide
  exact rbrSound_pcsTensorMulti_v7_ep1_of_budget shape arities (hmax.trans (by decide))
    hpos hsum_eq hk hbudget

end MultiPcsV7Ep1

/-! ## 3. Pinned-Shape Multi-Arity Tensor PCS `RbrSound` (`rbrSound_pcsTensorPMulti_v7_ep1`) -/

section PinnedMultiPcsV7Ep1

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
private theorem rbrSound_pcsTensorPMulti_of_nonempty_fp5 {F EF K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Fintype K]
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

omit [Inhabited D] [DecidableEq D] in
/-- **Pinned-shape multi-arity tensor PCS `RbrSound` for Protocol `v7` Endpoint 1**
(`v7Ep1FriParams`, `θ = 287 / 1024`, error `(3 / 4) / 2 ^ 261`), for every shard accepted by the
pinned verifier (`SupportedP starkModel sys v`) when `sys.maxLogDegree ≤ 23`. -/
theorem rbrSound_pcsTensorPMulti_v7_ep1 (sys : System Goldilocks D)
    (hfri : sys.fri = v7Ep1FriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hcap : 0 < sys.fri.maxLogArity)
    (v : ShardView Goldilocks GoldilocksExt5 D Fp5Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (287 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 261 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty_fp5 hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 27 := by
    have h1 := hs.height
    rw [hfri] at h1 ⊢
    dsimp only [v7Ep1FriParams] at h1 ⊢
    omega
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_v7_ep1_full _ _ hmax (scheduleOfShape_pos hcap) hsum_eq hk

end PinnedMultiPcsV7Ep1

/-! ## 4. Numeric Round Error Bound (`roundErrP_v7_ep1_le_261`) -/

section PinnedErrV7Ep1

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
private theorem div_card_fp5_le_261 {m : ℕ}
    (h : 4 * 2 ^ 261 * m ≤ 3 * Goldilocks.order ^ 5) :
    (m : ℝ) / Fintype.card Fp5Model ≤ (3 / 4 : ℝ) / 2 ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 * (m : ℝ) ≤ 3 * (Goldilocks.order : ℝ) ^ 5 := by
    exact_mod_cast h
  generalize (2 : ℝ) ^ 261 = t261 at hT hr ⊢
  rw [hcard, div_le_div_iff₀ hP hT]
  linarith

omit [Inhabited D] [DecidableEq D] in
/-- **Every round error of the pinned state function over `GoldilocksExt5` at `L = 14` is at most
`(3 / 4) / 2 ^ 261`** under the 5 exact integer hypotheses (`hC, hZ, hβ, hγ, hpin`). -/
theorem roundErrP_v7_ep1_le_261 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (i : ℕ) :
    roundErrP starkModel sys B 14 ((3 / 4 : ℝ) / 2 ^ 261) i ≤ (3 / 4 : ℝ) / 2 ^ 261 := by
  have hJ0 : ∀ j < 2, roundErrJ starkModel sys 14 ((3 / 4 : ℝ) / 2 ^ 261) j = 0 := fun j hj => by
    unfold roundErrJ; exact ite_eq_left hj
  have hJ : ∀ j, roundErrJ starkModel sys 14 ((3 / 4 : ℝ) / 2 ^ 261) j ≤ (3 / 4 : ℝ) / 2 ^ 261 := by
    intro j
    unfold roundErrJ
    split_ifs with h01 h2 h3
    · positivity
    · rw [starkModel_extData_d, mul_div_assoc', ← Nat.cast_mul]
      exact div_card_fp5_le_261 hC
    · rw [mul_div_assoc', ← add_div, ← Nat.cast_mul, ← Nat.cast_add]
      exact div_card_fp5_le_261 hZ
    · exact le_rfl
  unfold roundErrP pinPrefixErr
  split_ifs with h0 h1 h2
  · subst h0
    rw [hJ0 _ (by omega), add_zero]
    rw [show Nat.choose 14 2 = 91 by decide]
    exact div_card_fp5_le_261 hpin
  · subst h1
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_fp5_le_261 hβ
  · subst h2
    rw [hJ0 _ (by omega), add_zero]
    exact div_card_fp5_le_261 hγ
  · rw [zero_add]
    exact hJ (i - 1)

end PinnedErrV7Ep1

/-! ## 5. Classical ROM Incremental-Sponge Multi-Arity Pinned Batch STARK Soundness -/

section PinnedMultiStarkV7Ep1

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

set_option maxRecDepth 4000 in
/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
Protocol `v7` Endpoint 1 (`v7Ep1FriParams`, `θ = 287 / 1024`, `L = 14`) over `GoldilocksExt5`**,
with per-query error `(3 / 4) / 2 ^ 261`: the probability that `verifyBatchTensorMultiArityPinned`
(pruned paths, incremental sponge) accepts a batch within the bounds for which no choice of one
tuple per pair (shard, active circuit), each in its Johnson ball, satisfying every constraint and
taking at `z₀` the values the verifier absorbed, has balanced lookup messages over the whole batch
is at most `N · (3 / 4) / 2 ^ 261 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1 (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = v7Ep1FriParams)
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
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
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
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (287 / 1024) B
    hcap hplain Fp5Model.two_ne_zero hmainW hfixed hheightOk hN (Fp5Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 14) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [v7Ep1FriParams]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_v7_ep1 sys hfri hdeg hcap v hs)
    (roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

set_option maxRecDepth 4000 in
/-- **Protocol `v7` Endpoint 1 with 64-byte `Digest64` (`|Digest64| = 2 ^ 512`), literal
261-bit classical ROM bound**: `≤ N / 2 ^ 261` for all `3 * N ≤ 2 ^ 250` (in particular all
`N ≤ 2 ^ 248`, and all `N ≤ 2 ^ 128`). -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1_digest64
    (s₀ : Digest64) (sys : System Goldilocks Digest64) (hfri : sys.fri = v7Ep1FriParams)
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
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 3 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 250)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt5 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (287 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 261 := by
  refine (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_v7_ep1 B s₀ sys hfri hdeg
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv
    attempt).trans ?_
  set M : ℕ := Q + B.shards * shardQueriesPinnedSponge sys B 32
  rw [card_digest64, Nat.cast_pow, Nat.cast_ofNat]
  have hMr : 3 * (M : ℝ) ≤ (2 : ℝ) ^ 250 := by exact_mod_cast hQ
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have h512 : 2 * (2 : ℝ) ^ 512 = (2 : ℝ) ^ 250 * (4 * (2 : ℝ) ^ 261) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_succ']
  have ht261_pos : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  generalize (2 : ℝ) ^ 261 = t261 at h512 ht261_pos ⊢
  have hcol : 3 * (M : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 512) ≤ (M : ℝ) / (4 * t261) := by
    rw [h512, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : (0 : ℝ) < 4 * t261 := by positivity
    have hstep := mul_le_mul_of_nonneg_right hMr (mul_nonneg hM0 hpos.le)
    calc 3 * (M : ℝ) ^ 2 * (4 * t261)
        = (3 * (M : ℝ)) * ((M : ℝ) * (4 * t261)) := by ring
      _ ≤ (2 : ℝ) ^ 250 * ((M : ℝ) * (4 * t261)) := hstep
      _ = (M : ℝ) * ((2 : ℝ) ^ 250 * (4 * t261)) := by ring
  calc (M : ℝ) * ((3 / 4 : ℝ) / t261) + 3 * (M : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 512)
      ≤ (M : ℝ) * ((3 / 4 : ℝ) / t261) + (M : ℝ) / (4 * t261) :=
        add_le_add le_rfl hcol
    _ = (M : ℝ) / t261 := by ring

end PinnedMultiStarkV7Ep1

/-! ## 6. Direct QROM-Q1 128-Bit Post-Quantum Soundness Bridge (`qrom_soundness_v7_ep1_128`) -/

section QromBridgeV7Ep1

/-- Extract the list of prover messages from a fixed-challenge-type `Oracle.Transcript`. -/
def transcriptMsgs {Msg Chal : Type} : {i : ℕ} → Transcript Msg (fun _ => Chal) i → List Msg
  | _, .nil => []
  | _, .snoc t m _ => transcriptMsgs t ++ [m]

/-- Extract the list of verifier challenges from a fixed-challenge-type `Oracle.Transcript`. -/
def transcriptChals {Msg Chal : Type} : {i : ℕ} → Transcript Msg (fun _ => Chal) i → List Chal
  | _, .nil => []
  | _, .snoc t _ c => transcriptChals t ++ [c]

private theorem length_transcriptMsgs {Msg Chal : Type} :
    ∀ {i : ℕ} (t : Transcript Msg (fun _ => Chal) i), (transcriptMsgs t).length = i
  | _, .nil => rfl
  | _, .snoc t _ _ => by simp [transcriptMsgs, length_transcriptMsgs t]

private theorem length_transcriptChals {Msg Chal : Type} :
    ∀ {i : ℕ} (t : Transcript Msg (fun _ => Chal) i), (transcriptChals t).length = i
  | _, .nil => rfl
  | _, .snoc t _ _ => by simp [transcriptChals, length_transcriptChals t]

/-- Transcript-indexed state function of the Protocol `v7` Endpoint 1 multi-arity pinned batch
STARK IOP (`sdoomedPinnedL` with `pinPcsMulti` at `θ = 287 / 1024`). -/
def sdoomedPinnedMultiV7Ep1 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (i : ℕ)
    (t : Transcript (IMsg Goldilocks GoldilocksExt5 D Fp5Model)
      (fun _ => UTensorAns Fp5Model fslots slots width) i) : Prop :=
  sdoomedPinnedL starkModel sys V (287 / 1024) B
    (pinPcsMulti starkModel sys (287 / 1024)) (transcriptMsgs t) (transcriptChals t)

/-- **Full Pinned Multi-Arity Batch STARK IOP `RbrSound` at `(3 / 4) / 2 ^ 261`** over
`GoldilocksExt5` for Protocol `v7` Endpoint 1 (`v7Ep1FriParams`, `θ = 287 / 1024`, `L = 14`). -/
theorem rbrSound_sdoomedPinnedMulti_v7_ep1 {D : Type} [Inhabited D] [DecidableEq D]
    {fslots slots width : ℕ} (sys : System Goldilocks D)
    (V : Variant Goldilocks GoldilocksExt5 D) (B : Bounds)
    (hfri : sys.fri = v7Ep1FriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width) sys V B)
      (fun _ => (3 / 4 : ℝ) / 2 ^ 261) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hstep : PinPcsStep (pinPcsMulti (fslots := fslots) (slots := slots) (width := width)
      starkModel sys (287 / 1024)) ((3 / 4 : ℝ) / 2 ^ 261) :=
    pinPcsStep_multi hcap (by positivity) hfslots (by rw [hfri]; exact hslots) hwidth
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [v7Ep1FriParams]; omega)
      (fun v hs => rbrSound_pcsTensorPMulti_v7_ep1 sys hfri hdeg hcap v hs)
  intro i _ t m hd
  have hlen : (transcriptChals t).length = (transcriptMsgs t).length := by
    rw [length_transcriptChals, length_transcriptMsgs]
  refine (fractionLE_sdoomedPinnedL (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 14) (by rw [hlb]; norm_num) hfslots hstep hlen m hd).mono_right ?_
  exact roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin (transcriptMsgs t).length

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for Protocol `v7`
Endpoint 1 (Full Pinned Multi-Arity Batch STARK IOP over `GoldilocksExt5` + `Digest64`)**:
connects `rbrSound_sdoomedPinnedMulti_v7_ep1` directly to `Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq`,
proving `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2` for all
`Q + Nv ≤ 2 ^ 128` with zero custom axioms and zero `sorry`s. -/
theorem qrom_soundness_v7_ep1_128 {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hfri : sys.fri = v7Ep1FriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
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
    (rbrSound_sdoomedPinnedMulti_v7_ep1 sys V B hfri hdeg hC hZ hβ hγ hpin
      hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional sub-unit QROM-Q1 corollary for Protocol `v7` Endpoint 1 at `Q + Nv ≤ 2 ^ 128`:
`measProb Forge (runAlg alg (Q + Nv)) < 1`. -/
theorem qrom_soundness_v7_ep1_128_sub_one {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hfri : sys.fri = v7Ep1FriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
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
    (rbrSound_sdoomedPinnedMulti_v7_ep1 sys V B hfri hdeg hC hZ hβ hγ hpin
      hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Unconditional quadratic advantage decay for Protocol `v7` Endpoint 1:
for all `s ≤ 128` and `Q + Nv ≤ 2 ^ (128 - s)`, `measProb Forge ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_soundness_v7_ep1_128_decay {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hfri : sys.fri = v7Ep1FriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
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
    (rbrSound_sdoomedPinnedMulti_v7_ep1 sys V B hfri hdeg hC hZ hβ hγ hpin
      hfslots hslots hwidth r)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hs hN Forge hForge

/-- **Unconditional Zhandry Compressed-Oracle QROM-Q1 128-Bit PQ Soundness for the Standalone
Multi-Arity Tensor PCS (`v7Ep1FriParams`, `θ = 287 / 1024`) over `GoldilocksExt5` + `Digest64`.** -/
theorem qrom_pcs_soundness_v7_ep1_128 (shape : ClaimShape) (arities : List ℕ)
    (hmax : logMaxHeight v7Ep1FriParams.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + v7Ep1FriParams.logFinalHeight =
      logMaxHeight v7Ep1FriParams.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape) ≤ 32)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] :
    let wf := goldilocksExt5_wellFormed v7Ep1FriParams shape (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight v7Ep1FriParams.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt5_fieldModel v7Ep1FriParams shape arities wf hpos hsum
    ∀ (decodeChal : X → Option (Σ i,
        Transcript (PcsRbr.Msg Fp5Model P.numClaims)
          (GrindChal (powBitsMulti v7Ep1FriParams arities)
            (ChalTensorMulti P.ldt (maxWidth shape)
              (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape) P.queries)) i ×
        PcsRbr.Msg Fp5Model P.numClaims))
      (extractChal : ∀ i, Y →
        GrindChal (powBitsMulti v7Ep1FriParams arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape) P.queries) i),
      (∀ i
        (p : GrindChal (powBitsMulti v7Ep1FriParams arities)
          (ChalTensorMulti P.ldt (maxWidth shape)
            (maxOpeningsPerHeight v7Ep1FriParams.logBlowup shape) P.queries) i → Prop) (e : ℝ),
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
          (grindDoomed (powBitsMulti v7Ep1FriParams arities)
            (PcsRbr.doomedTensorMulti P.ldt P.shift
              (tensorCoordMulti v7Ep1FriParams shape arities) (287 / 1024) P.queries))
          decodeChal extractChal s.2 ∨
        DbHasCollision obs s.2) →
      measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  intro wf hsum P decodeChal extractChal hExtract obs hObs V_u hV alg hO Q Nv hN Forge _ hForge
  exact v7_compressed_oracle_128bit_pq
    (rbrSound_pcsTensorMulti_v7_ep1_full shape arities hmax hpos hsum_eq hk)
    (fun _ _ => le_rfl) (by positivity) le_rfl
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Tier-1 Parametric QROM-Q1 128-Bit PQ Soundness Bridge for Protocol `v7` Endpoint 1**
via `Cryptix.CertiFRI.Qrom.qrom_bcs_soundness_of_model`: for any `QromBcsLiftingModel Digest64` bounded by
conservative CMS19 constants (`C1 ≤ 32`, `C2 ≤ 128`) whose per-round error is bounded by a
Protocol `v7` Endpoint 1 pinned round error `roundErrP starkModel sys B 14 ((3 / 4) / 2 ^ 261) i`,
the forgery probability satisfies `m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2` for all
`m.Q + m.Nv ≤ 2 ^ 128`. -/
theorem qrom_soundness_v7_ep1_128_of_model
    (sys : System Goldilocks Digest64) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP starkModel sys B 14 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 :=
  qrom_bcs_soundness_of_model m hC1_le hC2_le
    (hε.trans (roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin i)) hN

/-- Tier-1 parametric sub-unit corollary at `m.Q + m.Nv ≤ 2 ^ 128`: `m.forgeProb < 1`. -/
theorem qrom_soundness_v7_ep1_128_of_model_sub_one
    (sys : System Goldilocks Digest64) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP starkModel sys B 14 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb < 1 :=
  qrom_bcs_sub_one_of_model m hC1_le hC2_le
    (hε.trans (roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin i)) hN

/-- Tier-1 parametric quadratic advantage decay corollary: for `s ≤ 128` and
`m.Q + m.Nv ≤ 2 ^ (128 - s)`, `m.forgeProb ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom_soundness_v7_ep1_128_of_model_decay
    (sys : System Goldilocks Digest64) (B : Bounds)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5)
    (m : QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP starkModel sys B 14 ((3 / 4 : ℝ) / 2 ^ 261) i)
    {s : ℕ} (hs : s ≤ 128) (hN : m.Q + m.Nv ≤ 2 ^ (128 - s)) :
    m.forgeProb ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  qrom_bcs_advantage_decay_of_model m hC1_le hC2_le
    (hε.trans (roundErrP_v7_ep1_le_261 sys B hC hZ hβ hγ hpin i)) hs hN

end QromBridgeV7Ep1

end Cryptix.CertiFRI.P3.GoldilocksExt5
