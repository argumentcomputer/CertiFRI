import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShard
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLogup

/-!
# Straight-line extraction for the one-shard verifier over `GoldilocksExt3` (binary folding)

Concrete instances of `knowledge_tensorFixed_field_unique_sq` and
`knowledge_tensorFixed_unique_sq` (`Exec/Stark/ExtractOneShard.lean`) at the `v6` parameters of
`P3/GoldilocksExt3JohnsonLogup.lean`: blowup `4` (`logBlowup = 2`), at least `128` queries,
query proof of work `20`, agreement `θ = 569 / 1024`, Johnson list bound `L = 5`. The opening
protocol has per-round error `(3 / 4) / 2 ^ 128`; the selection by the openings adds to the round
of the out-of-domain point the separation of the stage-1 ball,
`25 · 2 ^ maxLogDegree / |Fp3| ≤ 2 ^ -150` for `maxLogDegree ≤ 29`, so the per-round error is
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150`.

## Main results

* `roundErrJ1O_le_128`: the round errors of the refined state function.
* `knowledge_tensorFixed_v6_569_field_unique_sq`: knowledge soundness with balance in the field,
  without the checks of integer balance.
* `knowledge_tensorFixed_v6_569_checked_unique_sq`: knowledge soundness for the statement of one
  shard (`OneShardStatementHolds`), with the checks of an admissible key, of the numeric bounds,
  of integer balance for one shard and of the shape of the fixed traces.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D] in
/-- **The round errors of the refined single-shard state function at `v6`**: those of
`roundErrJ1_le_128`, plus at most `1 / 2 ^ 150` for the separation of the stage-1 ball at the
out-of-domain point when `maxLogDegree ≤ 29`. -/
theorem roundErrJ1O_le_128 (sys : System Goldilocks D) (B : Bounds)
    (hB : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (5 * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hlog : sys.maxLogDegree ≤ 29) (i : ℕ) :
    roundErrJ1O starkModel sys B 5 ((3 / 4 : ℝ) / 2 ^ 128) i ≤
      (3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150 := by
  unfold roundErrJ1O
  refine add_le_add (roundErrJ1_le_128 sys B 5 hB hG hC hZ i) ?_
  split_ifs
  · have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
      rw [Fp3Model.card_fp3Model, Nat.cast_pow]
    have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
      rw [← hcard]; exact_mod_cast Fintype.card_pos
    have hpow : ((2 ^ sys.maxLogDegree : ℕ) : ℝ) ≤ 2 ^ 29 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlog
    have hord : (2 : ℝ) ^ 29 * 25 * 2 ^ 150 ≤ (Goldilocks.order : ℝ) ^ 3 := by
      have : (2 ^ 29 * 25 * 2 ^ 150 : ℕ) ≤ Goldilocks.order ^ 3 := by
        norm_num [Goldilocks.order]
      exact_mod_cast this
    rw [hcard]
    have h1 : ((5 : ℕ) : ℝ) * ((5 : ℕ) * (((2 ^ sys.maxLogDegree : ℕ) : ℝ) /
        (Goldilocks.order : ℝ) ^ 3)) = 25 * ((2 ^ sys.maxLogDegree : ℕ) : ℝ) /
          (Goldilocks.order : ℝ) ^ 3 := by
      push_cast; ring
    rw [h1, div_le_div_iff₀ hP (by positivity)]
    nlinarith
  · positivity

/-- **Knowledge soundness of the one-shard verifier at `v6` over `GoldilocksExt3` for a key
generated from the fixed traces `T`, with balance in the field and the stage-1 tuple determined
by the openings, charging the squeeze queries.** With the checks of an admissible key, of the
numeric bounds and of the shape of the fixed traces, one shard and `sys.maxLogDegree + 2 ≤ 31`:
for an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability
that the verifier accepts an attempt `(d, a)` with `a` within the bounds while the extraction
from the final log (`extractOneShard`) is not valid (`ExtractedOneShardFieldValid`) is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ + fixedRootQueries) ^ 2
/ (2 |D|)`, `S = 1`. -/
theorem knowledge_tensorFixed_v6_569_field_unique_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldValid s₀ starkModel sys T (569 / 1024) l (attempt out.1))
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_tensorFixed_field_unique_sq s₀ starkModel sys T (569 / 1024) B.toBounds hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1O_le_128 sys B.toBounds hB hG hC hZ (by omega)) (by positivity) hT hadv hadvS
    attempt

/-- **Knowledge soundness of the one-shard verifier at `v6` over `GoldilocksExt3` for a key
generated from the fixed traces `T`, with the stage-1 tuple determined by the openings, charging
the squeeze queries.** With the checks of `knowledge_tensorFixed_v6_569_field_unique_sq` and the
check of integer balance for one shard: the probability that the verifier accepts an attempt
`(d, a)` with `a` within the bounds and claims and messages that pass `statementOk`, while the
extracted family does not witness `OneShardStatementHolds` or the stage-1 tuple is not
determined by the openings (`ExtractedOneShardValid`), is at most the same bound. -/
theorem knowledge_tensorFixed_v6_569_checked_unique_sq (s₀ : D) (sys : System Goldilocks D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ ExtractedOneShardValid s₀ starkModel sys T (569 / 1024) B l (attempt out.1))
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  exact knowledge_tensorFixed_unique_sq s₀ starkModel sys T (569 / 1024) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1O_le_128 sys B.toBounds hB hG hC hZ (by omega)) (by positivity) hkey hT hadv hadvS
    attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3
