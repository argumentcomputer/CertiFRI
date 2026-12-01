import CertiFriProofs.P3.GoldilocksExt3JohnsonPinned
import CertiFriProofs.P3.GoldilocksExt3JohnsonPinnedMulti

/-!
# Soundness of pinned proofs of one shard over `GoldilocksExt3`

Under stage-1 pinning a single proof is a pinned batch of one shard and no messages
(multi-stark's `prove_one_shard`; `Profile.oneShard`, `Profile.verifyBytesPinned_oneShard`).
Its soundness is the pinned batch headline at bounds of one shard: the corollaries below are
`soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked` and its variable-arity and 32-byte
digest counterparts at `B.shards = 1`.

At one shard the round errors do not grow with the number of circuits beyond what the checks
state: the lookup rounds are those of unique decoding (`2 · itemBound`,
`2 · itemBound · lenBound` points, which `Admissible.numericOk` bounds with the factor `L`), and
the pinning round is `circuits · C(L, 2) · 2 ^ maxLogDegree` points
(`Admissible.pinningOk_of_shards_eq_one`). Without pinning, the lookup rounds of a shard of
`circuits` circuits carry the factor `L ^ circuits` (`selLookupErrJ`,
`Exec/Stark/JohnsonLookupsBatch.lean`).

## Contents

* `soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked`, `_digest32_checked`: folding by two,
  `logBlowup = 2`, at least `128` queries, query proof of work `20`, `θ = 569 / 1024`, `L = 5`.
* `soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked`,
  `_ultraCompact400KBZk_checked` and their `_digest32_checked` forms: folding by up to eight,
  `FriParams.compact400KBBalanced` (`L = 8`) and `FriParams.ultraCompact400KBZk` (`L = 10`).
-/

namespace CertiFri.P3.GoldilocksExt3

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.Oracle CertiFri.PcsRbr OracleComp CertiFri.P3.Exec

section OneShard

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- **Pinned proofs of one shard at `v6` (`θ = 569 / 1024`, `L = 5`)**: for bounds of one shard
and any number of circuits, the probability that `verifyBatchTensorPinned` (pruned paths,
incremental sponge) accepts a proof within the bounds for which no choice of one tuple per active
circuit, each in its Johnson ball, satisfying every constraint and taking at `z₀` the values the
verifier absorbed, has balanced lookup messages is at most
`N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`, `N = Q + shardQueriesPinnedSponge`. -/
theorem soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked (s₀ : D)
    (sys : System Goldilocks D) (hB : B.shards = 1)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      (Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have h := soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked B s₀ sys hbl hqn hqpow hadm
    hnum hpinOk hmainOk hfslots hslots hcommit hquery hwidth hadv attempt
  rwa [hB, one_mul] at h

/-- `soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked` with the 32-byte digest:
`≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`. -/
theorem soundness_oneShardPinnedPrunedSpongeJ_v6_569_digest32_checked (s₀ : Digest)
    (sys : System Goldilocks Digest) (hB : B.shards = 1)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      ((Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  have h := soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked B s₀ sys hbl hqn
    hqpow hadm hnum hpinOk hmainOk hfslots hslots hcommit hquery hwidth hadv
    (by rwa [hB, one_mul]) attempt
  rwa [hB, one_mul] at h

/-- **Pinned proofs of one shard folding by up to eight, `FriParams.compact400KBBalanced`
(`θ = 77 / 256`, `L = 8`)**: as `soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked`, for
`verifyBatchTensorMultiArityPinned`. -/
theorem soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked
    (s₀ : D) (sys : System Goldilocks D) (hB : B.shards = 1)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      (Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have h := soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked
    B s₀ sys hfri hadm hnum hpinOk hmainOk hfslots hslots hwidth hadv attempt
  rwa [hB, one_mul] at h

/-- **Pinned proofs of one shard folding by up to eight, `FriParams.ultraCompact400KBZk`
(`θ = 37 / 128`, `L = 10`)**, ordinary (non-hiding) proof shape: as
`soundness_oneShardPinnedPrunedSpongeJ_v6_569_checked`, for
`verifyBatchTensorMultiArityPinned`. -/
theorem soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked
    (s₀ : D) (sys : System Goldilocks D) (hB : B.shards = 1)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      (Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have h := soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked
    B s₀ sys hfri hadm hnum hpinOk hmainOk hfslots hslots hwidth hadv attempt
  rwa [hB, one_mul] at h

/-- `soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_checked` with the
32-byte digest: `≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`. -/
theorem
    soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (hB : B.shards = 1)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      ((Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  have h :=
    soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_compact400KBBalanced_digest32_checked
      B s₀ sys hfri hadm hnum hpinOk hmainOk hfslots hslots hwidth hadv (by rwa [hB, one_mul])
      attempt
  rwa [hB, one_mul] at h

/-- `soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_checked` with the
32-byte digest: `≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`. -/
theorem
    soundness_oneShardTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (hB : B.shards = 1)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + shardQueriesPinnedSponge sys B.toBounds 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds true adv attempt) [] ≤
      ((Q + shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  have h :=
    soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ultraCompact400KBZk_digest32_checked
      B s₀ sys hfri hadm hnum hpinOk hmainOk hfslots hslots hwidth hadv (by rwa [hB, one_mul])
      attempt
  rwa [hB, one_mul] at h

end OneShard

end CertiFri.P3.GoldilocksExt3
