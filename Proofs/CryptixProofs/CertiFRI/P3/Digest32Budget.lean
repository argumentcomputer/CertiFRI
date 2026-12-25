import CryptixProofs.CertiFRI.P3.GoldilocksExt3Ud160
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLookups
import CryptixProofs.CertiFRI.P3.Budget128Arith

/-!
# Literal `N / 2 ^ 128` bounds for the 32-byte digest

With the shipped 32-byte digest (`Digest`, `|D| = 2 ^ 256`) the STARK soundness theorems over
`GoldilocksExt3` bound the error by `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 · 2 ^ 256)`, where `N`
counts the adversary's and the verifier's oracle queries. By `Budget128.digest32_budget` this is at
most `N / 2 ^ 128` whenever `6 N ≤ 2 ^ 128`, so these theorems give a literal 128-bit statement
for every adversary below about `2 ^ 125.4` queries, with no change to the hash.

Corollaries:

* `soundness_verifyBatchTensorPrunedSponge_ud160_digest32_budget` and
  `soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32_budget`: unique decoding at
  `(lb 2, q ≥ 160, pow 20)`, constraint soundness and lookup balance.
* `soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest32` and `_v6_71_digest32`: Johnson
  regime at `(lb 2, q ≥ 128, pow 20)`, constraint soundness through Johnson balls.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_digest32` and
  `_ultraCompact400KBZk_digest32`: the multi-arity Johnson instances.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32` and
  `_ultraCompact400KBZk_digest32`: the multi-arity Johnson instances with one witness for
  constraint satisfaction and lookup balance, for one circuit and one shard.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section Digest32Budget

variable {fslots slots width : ℕ} (B : Bounds)

/-- **`BLAKE3-256` (`Digest`) unique-decoding STARK constraint soundness at
`(lb 2, q ≥ 160, pow 20)`, literal bound:** `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorPrunedSponge_ud160_digest32_budget (s₀ : Digest)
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
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - 3071 / 8192) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 :=
  (soundness_verifyBatchTensorPrunedSponge_ud160_digest32 B s₀ sys hbl hqn hqpow hfixed hheightOk
    hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv attempt).trans
    (Budget128.digest32_budget_nat hQ)

/-- **`BLAKE3-256` (`Digest`) unique-decoding STARK lookup balance at
`(lb 2, q ≥ 160, pow 20)`, literal bound:** `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32_budget (s₀ : Digest)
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
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B l
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 :=
  (soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32 B s₀ sys hbl hqn hqpow hplain
    hfixed hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv
    attempt).trans (Budget128.digest32_budget_nat hQ)

/-- **Johnson-regime `v6` STARK soundness (`θ = 569 / 1024`, `L = 5`), `BLAKE3-256` (`Digest`)
literal bound:** `≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`, for ANY
number of shards. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine (soundness_verifyBatchTensorPrunedSpongeJ_v6_569 B s₀ sys hbl hqn hqpow hfixed hheightOk
    hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt).trans ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **Johnson-regime `v6` STARK soundness (`θ = 71 / 128`, `L = 5`), `BLAKE3-256` (`Digest`)
literal bound:** `≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`, for ANY
number of shards. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_71_digest32 (s₀ : Digest)
    (sys : System Goldilocks Digest)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (71 / 128) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine (soundness_verifyBatchTensorPrunedSpongeJ_v6_71 B s₀ sys hbl hqn hqpow hfixed hheightOk
    hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt).trans ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **Johnson-regime `EP1` STARK soundness for `FriParams.compact400KBBalanced`
(`θ = 77 / 256`, `L = 8`), `BLAKE3-256` (`Digest`) literal bound:** `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  refine le_trans (soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced B s₀
    sys hfri hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **Johnson-regime `EP1` STARK soundness for `FriParams.ultraCompact400KBZk`
(`θ = 37 / 128`, `L = 10`), `BLAKE3-256` (`Digest`) literal bound:** `≤ N / 2 ^ 128` for
`N = Q + S_max · shardQueries` with `6 N ≤ 2 ^ 128`, for ANY number of shards. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  refine le_trans (soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk B s₀
    sys hfri hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **Johnson-regime `EP1` constraints and lookup balance with one witness for
`FriParams.compact400KBBalanced` (`θ = 77 / 256`, `L = 8`), `BLAKE3-256` (`Digest`) literal
bound:** `≤ N / 2 ^ 128` for `N = Q + shardQueries` with `6 N ≤ 2 ^ 128`, for a system of one
circuit with plain lookups and bounds of one shard. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (hshards : B.shards = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  refine le_trans (soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced B s₀
    sys hfri hone hplain hshards hfixed hheightOk hN hNp hC hZ hβ hγ hfslots hslots hwidth hadv
    attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

/-- **Johnson-regime `EP1` constraints and lookup balance with one witness for
`FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`), `BLAKE3-256` (`Digest`) literal
bound:** `≤ N / 2 ^ 128` for `N = Q + shardQueries` with `6 N ≤ 2 ^ 128`, for a system of one
circuit with plain lookups and bounds of one shard. Like the theorem it follows from, it covers
the ordinary (non-hiding) proof shape with the FRI parameters of the zero-knowledge profile, not
the hiding-shape verifier (`Cryptix/CertiFRI/Stark/VerifierZk.lean`). -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (hshards : B.shards = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPrunedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  intro hcap
  refine le_trans (soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk B s₀
    sys hfri hone hplain hshards hfixed hheightOk hN hNp hC hZ hβ hγ hfslots hslots hwidth hadv
    attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  exact Budget128.digest32_budget_nat hQ

end Digest32Budget

end Cryptix.CertiFRI.P3.GoldilocksExt3
