import CryptixProofs.CertiFRI.P3.GoldilocksExt3Soundness
import CryptixProofs.CertiFRI.P3.Budget128Arith

/-!
# Unique-decoding STARK soundness with lookups at `(lb 2, q ≥ 160, pow 20)` over `GoldilocksExt3`

Concrete instance of the unique-decoding tensor STARK theorems of
`P3/GoldilocksExt3Soundness.lean` (incremental sponge `c = 3 / 2`, pruned MMCS,
`Stark.verifyBatchTensor`, any number of shards) at `logBlowup = 2`, `numQueries ≥ 160`,
`queryPowBits = 20`, with per-query error `(3 / 4) / 2 ^ 128`.

The unique-decoding theorems need `2 δ + (1 / 2) ^ logBlowup < 1` strictly. At `logBlowup = 2`
the radius `δ = 3 / 8` meets this with equality, so the instance is taken at
`δ = 3071 / 8192` (`2 δ + 1 / 4 = 8190 / 8192`), where the query phase still costs at most
`(5121 / 8192) ^ 160 / 2 ^ 20 ≤ (3 / 4) / 2 ^ 128` (`Budget128.ud160_query_le`).

* `pcsErrTensor_ud160_le`: the tensor PCS error at this radius is at most `(3 / 4) / 2 ^ 128`
  when every matrix has at most `2 ^ 32` columns and at most `2 ^ 32` opening groups share a
  height.
* `roundErr_ud160_le`, `starkErrTensor_ud160_le`: every STARK round error, hence
  `starkErrTensor`, is at most `(3 / 4) / 2 ^ 128`, under explicit size hypotheses for the two
  LogUp rounds (`itemBound`, `lenBound`), the constraint round (`constraintBound`) and the
  out-of-domain round (`zetaBound`, `cosetBound`).
* `soundness_verifyBatchTensorPrunedSponge_ud160` (constraint soundness) and
  `soundness_verifyBatchTensorPrunedSponge_lookups_ud160` (lookup balance): bound
  `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)` for `N = Q + S_max · shardQueries`.
* `_digest32` corollaries with `|D| = 2 ^ 256` substituted, and `_digest64` corollaries with the
  literal bound `≤ N / 2 ^ 128` for `N ≤ 2 ^ 128`. The literal `≤ N / 2 ^ 128` for the 32-byte
  digest, under `6 N ≤ 2 ^ 128`, is in `P3/Digest32Budget.lean`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section Ud160Err

variable {D : Type}

/-- **Tensor PCS error at `δ = 3071 / 8192`.** For a system with `logBlowup = 2`, at least `160`
queries, query proof of work `20`, traces of height at most `2 ^ 32`, matrices of at most `2 ^ 32`
columns and at most `2 ^ 32` opening groups per height, every term of `pcsErrTensor` is at most
`(3 / 4) / 2 ^ 128`. -/
theorem pcsErrTensor_ud160_le (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2)
    (hqn : 160 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (htwo : sys.maxLogDegree ≤ 32) (hW : maxWidthBound sys 3 ≤ 2 ^ 32)
    (hO : maxOpeningsBound sys ≤ 2 ^ 32) :
    pcsErrTensor (K := Fp3Model) sys 3 (3071 / 8192) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hT : ((tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (maxOpeningsBound sys) : ℕ) : ℝ) ≤ 64 := by
    have h1 := tensorNumChallenges_le_of_le_pow hW
    have h2 := tensorNumChallenges_le_of_le_pow hO
    exact_mod_cast (by omega : tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (maxOpeningsBound sys) ≤ 64)
  have hH : (2 : ℝ) ^ (sys.maxLogDegree + sys.fri.logBlowup) ≤ 2 ^ 34 := by
    exact_mod_cast Nat.pow_le_pow_right two_pos
      (by omega : sys.maxLogDegree + sys.fri.logBlowup ≤ 34)
  have hE : (1 : ℝ) ≤ 2 ^ sys.fri.commitPowBits := by
    exact_mod_cast Nat.one_le_pow sys.fri.commitPowBits 2 two_pos
  have hcard : (2 : ℝ) ^ 191 ≤ (Fintype.card Fp3Model : ℝ) := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
    exact two_pow_191_le_goldilocks_cube
  unfold pcsErrTensor
  rw [hqpow]
  exact Budget128.ud160_pcs_le _ _ _ _ _ hT (by positivity) hH hcard hE hqn

/-- **Every STARK round error at `δ = 3071 / 8192` is at most `(3 / 4) / 2 ^ 128`.** Rounds `0`
and `1` are the LogUp challenges `β`, `γ`, round `2` the constraint challenge, round `3` the
out-of-domain point, and later rounds the opening protocol (`pcsErrTensor_ud160_le`). -/
theorem roundErr_ud160_le (sys : System Goldilocks D) (B : Bounds) (hbl : sys.fri.logBlowup = 2)
    (hqn : 160 ≤ sys.fri.numQueries) (hqpow : sys.fri.queryPowBits = 20)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32) (i : ℕ) :
    roundErr starkModel sys B (pcsErrTensor (K := Fp3Model) sys 3 (3071 / 8192)) i ≤
      (3 / 4 : ℝ) / 2 ^ 128 := by
  have hpcs := pcsErrTensor_ud160_le sys hbl hqn hqpow htwo hW hO
  unfold roundErr
  split_ifs with h0 h1 h2 h3
  · exact Budget128.natCast_div_le _ _ Fintype.card_pos
      (by rw [Fp3Model.card_fp3Model]; exact hI)
  · exact Budget128.natCast_div_le _ _ Fintype.card_pos
      (by rw [Fp3Model.card_fp3Model]; exact hL)
  · exact Budget128.natCast_div_le _ _ Fintype.card_pos
      (by rw [Fp3Model.card_fp3Model]; exact hC)
  · exact Budget128.natCast_div_le _ _ Fintype.card_pos
      (by rw [Fp3Model.card_fp3Model]; exact hZ)
  · exact hpcs

/-- **`starkErrTensor` at `δ = 3071 / 8192` is at most `(3 / 4) / 2 ^ 128`**, under the
hypotheses of `roundErr_ud160_le`. -/
theorem starkErrTensor_ud160_le (sys : System Goldilocks D) (B : Bounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32) :
    starkErrTensor starkModel sys B (3071 / 8192) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hpcs := pcsErrTensor_ud160_le sys hbl hqn hqpow htwo hW hO
  have hr := roundErr_ud160_le sys B hbl hqn hqpow htwo hI hL hC hZ hW hO
  unfold starkErrTensor
  exact max_le (max_le (hr 0) (hr 1)) (max_le (max_le (hr 2) (hr 3)) hpcs)

end Ud160Err

section Ud160Stark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Unique-decoding STARK constraint soundness at `(lb 2, q ≥ 160, pow 20)`**: incremental-sponge
(`c = 3 / 2`) pruned `Stark.verifyBatchTensor` over `GoldilocksExt3`, for ANY number of shards
`S ≤ B.shards`, at agreement `1 - 3071 / 8192`, with per-query error `(3 / 4) / 2 ^ 128`. -/
theorem soundness_verifyBatchTensorPrunedSponge_ud160 (s₀ : D) (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - 3071 / 8192) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (soundness_verifyBatchTensorPrunedSponge s₀ sys B (δ := 3071 / 8192) (by norm_num)
    (by rw [hbl]; exact Budget128.ud160_rate) hfixed hheightOk hN hNp htwo hfslots hslots hcommit
    hquery hwidth hadv attempt).trans ?_
  exact Budget128.mul_add_le_mul_add (Nat.cast_nonneg _)
    (starkErrTensor_ud160_le sys B hbl hqn hqpow htwo hI hL hC hZ hW hO)

/-- **Unique-decoding STARK lookup balance at `(lb 2, q ≥ 160, pow 20)`**: incremental-sponge
(`c = 3 / 2`) pruned `Stark.verifyBatchTensor` over `GoldilocksExt3`, for ANY number of shards
`S ≤ B.shards`, at agreement `1 - 3071 / 8192`, with per-query error `(3 / 4) / 2 ^ 128`. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_ud160 (s₀ : D)
    (sys : System Goldilocks D) (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B l
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (soundness_verifyBatchTensorPrunedSponge_lookups s₀ sys B (δ := 3071 / 8192)
    (by norm_num) (by rw [hbl]; exact Budget128.ud160_rate) hplain hfixed hheightOk hN hNp htwo
    hfslots hslots hcommit hquery hwidth hadv attempt).trans ?_
  exact Budget128.mul_add_le_mul_add (Nat.cast_nonneg _)
    (starkErrTensor_ud160_le sys B hbl hqn hqpow htwo hI hL hC hZ hW hO)

end Ud160Stark

section Ud160Digests

variable {fslots slots width : ℕ} (B : Bounds)

/-- **`BLAKE3-256` (`Digest`) unique-decoding STARK constraint soundness at
`(lb 2, q ≥ 160, pow 20)`**: `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 · 2 ^ 256)`. -/
theorem soundness_verifyBatchTensorPrunedSponge_ud160_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - 3071 / 8192) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * (2 : ℝ) ^ 256) := by
  have h := soundness_verifyBatchTensorPrunedSponge_ud160 B s₀ sys hbl hqn hqpow hfixed hheightOk
    hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **`BLAKE3-256` (`Digest`) unique-decoding STARK lookup balance at
`(lb 2, q ≥ 160, pow 20)`**: `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 · 2 ^ 256)`. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B l
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * (2 : ℝ) ^ 256) := by
  have h := soundness_verifyBatchTensorPrunedSponge_lookups_ud160 B s₀ sys hbl hqn hqpow hplain
    hfixed hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv
    attempt
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **`BLAKE2b-512` (`Digest64`) unique-decoding STARK constraint soundness at
`(lb 2, q ≥ 160, pow 20)`, literal bound:** `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorPrunedSponge_ud160_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - 3071 / 8192) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine (soundness_verifyBatchTensorPrunedSponge_ud160 B s₀ sys hbl hqn hqpow hfixed hheightOk
    hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv attempt).trans ?_
  have hcol := digest64_sponge_collision_le_quarter_128 hQ
  calc ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest64)
      ≤ ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / (4 * 2 ^ 128) :=
        add_le_add le_rfl hcol
    _ = ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by ring

/-- **`BLAKE2b-512` (`Digest64`) unique-decoding STARK lookup balance at
`(lb 2, q ≥ 160, pow 20)`, literal bound:** `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest64 (s₀ : Digest64)
    (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B l
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine (soundness_verifyBatchTensorPrunedSponge_lookups_ud160 B s₀ sys hbl hqn hqpow hplain
    hfixed hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv
    attempt).trans ?_
  have hcol := digest64_sponge_collision_le_quarter_128 hQ
  calc ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest64)
      ≤ ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / (4 * 2 ^ 128) :=
        add_le_add le_rfl hcol
    _ = ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by ring

end Ud160Digests

end Cryptix.CertiFRI.P3.GoldilocksExt3
