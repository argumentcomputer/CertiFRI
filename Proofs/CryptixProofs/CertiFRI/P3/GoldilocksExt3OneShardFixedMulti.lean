import CryptixProofs.CertiFRI.Exec.Stark.OneShardFixedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFixed

/-!
# The one-shard variable-arity tensor verifier over `GoldilocksExt3` for a generated key

Concrete instances of `soundness_tensorFixedMulti_sq` (`Exec/Stark/OneShardFixedMulti.lean`) at the
two `EP1` presets of `P3/GoldilocksExt3JohnsonLogup.lean`, folding with arity up to `8` and a
final polynomial of length `256`:

* `FriParams.compact400KBBalanced`: `logBlowup 4`, `58` queries, query proof of work `28`,
  agreement `θ = 77 / 256`, Johnson list bound `L = 8`, traces of height at most `2 ^ 28`
  (`sys.maxLogDegree + 4 ≤ 32`);
* `FriParams.ultraCompact400KBZk`: `logBlowup 4`, `55` queries, query proof of work `30`,
  agreement `θ = 37 / 128`, Johnson list bound `L = 10`, traces of height at most `2 ^ 27`
  (`sys.maxLogDegree + 4 ≤ 31`).

The per-round error is `(3 / 4) / 2 ^ 128`. The hypotheses on the system are `Bool` checks of a
key and a profile (`System.admissible`, `Admissible.numericOk` at `L`, `oneShardBalanceKeyOk`),
the shape check of the fixed traces (`fixedTraceOk`), one shard (`B.shards = 1`) and decidable
inequalities on the key. None of them reads the commitment to the fixed traces.

## Main results

* `soundness_tensorFixedMulti_compact400KBBalanced_checked_sq`,
  `soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq`: for an adversary with at most `Q`
  queries, at most `Qs` of them squeeze queries, an attempt is accepted with a statement that does
  not hold (`OneShardStatementHolds`) with probability at most
  `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
  `S = 1`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries.**
With the checks of an admissible key, of the numeric bounds at `L = 8`, of integer balance for
one shard, of the shape of the fixed traces and traces of height at most `2 ^ 28`: for an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the verifier accepts an attempt `(d, a)` with `a` within the bounds and claims and messages that
pass `statementOk`, whose statement does not hold, is at most
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)`. -/
theorem soundness_tensorFixedMulti_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_tensorFixedMulti_sq s₀ starkModel sys T (77 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, charging the squeeze queries.**
As `soundness_tensorFixedMulti_compact400KBBalanced_checked_sq`, with the numeric bounds at
`L = 10` and traces of height at most `2 ^ 27`. -/
theorem soundness_tensorFixedMulti_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            statementOk sys (preambleClaims (attempt out.1).2.preamble)
              (attempt out.1).2.preamble.messages = true ∧
            ¬ OneShardStatementHolds starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_tensorFixedMulti_sq s₀ starkModel sys T (37 / 128) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hkey hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3
