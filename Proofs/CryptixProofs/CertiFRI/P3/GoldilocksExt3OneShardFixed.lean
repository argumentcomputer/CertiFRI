import CryptixProofs.CertiFRI.Exec.Stark.OneShardFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLogup

/-!
# The one-shard tensor verifier over `GoldilocksExt3` for a key generated from fixed traces

Concrete instance of `soundness_tensorFixed_sq` (`Exec/Stark/OneShardFixed.lean`), binary arity,
at the `v6` parameters of `P3/GoldilocksExt3JohnsonLogup.lean`: blowup `4` (`logBlowup = 2`), at
least `128` queries, query proof of work `20`, agreement `θ = 569 / 1024`, Johnson list bound
`L = 5`, per-round error `(3 / 4) / 2 ^ 128`. The hypotheses on the system are `Bool` checks of a
key and a profile (`System.admissible`, `Admissible.numericOk`, `oneShardBalanceKeyOk`), the shape
check of the fixed traces (`fixedTraceOk`), one shard (`B.shards = 1`) and two decidable
inequalities on the key (`sys.maxLogDegree + 2 ≤ 31`, `fslotsBound sys 3 ≤ fslots`). None of them
reads the commitment to the fixed traces, so they hold for every system `sys.withFixedCommit d`
as soon as they hold for `sys`.

## Main result

* `soundness_tensorFixed_v6_569_checked_sq`: for an adversary with at most `Q` queries, at most
  `Qs` of them squeeze queries, an attempt is accepted with a statement that does not hold
  (`OneShardStatementHolds`) with probability at most
  `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
  `S = 1`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **The one-shard tensor batch verifier at `v6` over `GoldilocksExt3`, for a key generated
from the fixed traces `T`, charging the squeeze queries**, with the checks of an admissible key,
of the numeric bounds, of integer balance for one shard and of the shape of the fixed traces: for
an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the verifier accepts an attempt `(d, a)` with `a` within the bounds and claims and messages that
pass `statementOk`, whose statement does not hold, is at most
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)`. -/
theorem soundness_tensorFixed_v6_569_checked_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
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
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  exact soundness_tensorFixed_sq s₀ starkModel sys T (569 / 1024) B hplain Fp3Model.two_ne_zero
    hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 5 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3
