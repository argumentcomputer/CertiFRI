import CryptixProofs.CertiFRI.Exec.Stark.OneShardField
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFixed

/-!
# The one-shard tensor verifier over `GoldilocksExt3` with lookup balance in the field

Concrete instances, binary arity, at the `v6` parameters of
`P3/GoldilocksExt3JohnsonLogup.lean` (blowup `4`, at least `128` queries, query proof of work
`20`, `θ = 569 / 1024`, `L = 5`, per-round error `(3 / 4) / 2 ^ 128`), of the theorems of
`Exec/Stark/OneShardField.lean`. The hypotheses on the system are the `Bool` checks
`System.admissible` and `Admissible.numericOk`, one shard, and `sys.maxLogDegree + 2 ≤ 31`; there
is no check of integer balance.

## Main results

* `soundness_tensorFixedField_v6_569_checked_sq`: for a key generated from fixed traces, the
  event that an accepted attempt fails `OneShardStatementHoldsField`.
* `soundness_verifyBatchTensorPrunedSpongeJ1_v6_569_checked_sq`: for a fixed system, the event
  that an accepted batch has no tuple of the Johnson ball satisfying the constraints and balance
  in the field (`BatchViolatesOrUnbalancedTensorPrunedSpongeJ1`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **The one-shard tensor batch verifier at `v6` over `GoldilocksExt3`, for a key generated from
the fixed traces `T`, with lookup balance in the field, charging the squeeze queries.** The
hypotheses of `soundness_tensorFixed_v6_569_checked_sq` without `oneShardBalanceKeyOk`; the event
is that an attempt `(d, a)` with `a` within the bounds is accepted while
`OneShardStatementHoldsField` fails. -/
theorem soundness_tensorFixedField_v6_569_checked_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsField starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_tensorFixedField_sq s₀ starkModel sys T (569 / 1024) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 5 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard tensor batch verifier at `v6` over `GoldilocksExt3`, for a fixed system, with
constraints and lookup balance in the field, charging the squeeze queries.** -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1_v6_569_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 2 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f
              (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ1_sq s₀ starkModel sys (569 / 1024) B.toBounds
    hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide))
    hshards1 hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorJointJ_v6_569 sys hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 5 hB hG hC hZ) (by positivity) hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3
