import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardField
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardMulti

/-!
# Straight-line extraction over `GoldilocksExt3` for the field statement of one shard

Concrete instances of `knowledge_tensorFixed_fieldWitness_unique_sq` and
`knowledge_tensorFixedMulti_fieldWitness_unique_sq` (`Exec/Stark/ExtractOneShardField.lean`) at
`v6` and at the two `EP1` presets, with the hypotheses of the field-balance soundness instances
(`soundness_tensorFixedField_v6_569_checked_sq`): no check of integer balance on the key, none
on the claims and messages. Per-round error `(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150`.

## Main results

* `knowledge_tensorFixedField_v6_569_unique_sq`
* `knowledge_tensorFixedMultiField_compact400KBBalanced_unique_sq`
* `knowledge_tensorFixedMultiField_ultraCompact400KBZk_unique_sq`
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **Knowledge soundness of the one-shard verifier at `v6` over `GoldilocksExt3` for a key
generated from the fixed traces `T`, with balance in the field and the stage-1 tuple determined
by the openings, charging the squeeze queries.** With the checks of an admissible key, of the
numeric bounds and of the shape of the fixed traces, one shard and `sys.maxLogDegree + 2 ≤ 31`:
for an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability
that the verifier accepts an attempt `(d, a)` with `a` within the bounds while the extraction
from the final log (`extractOneShard`) is not valid for the field statement of one shard
(`ExtractedOneShardFieldWitnessValid`) is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ + fixedRootQueries) ^ 2
/ (2 |D|)`, `S = 1`. -/
theorem knowledge_tensorFixedField_v6_569_unique_sq (s₀ : D) (sys : System Goldilocks D)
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
          ¬ ExtractedOneShardFieldWitnessValid s₀ starkModel sys T (569 / 1024) B l
            (attempt out.1))
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact knowledge_tensorFixed_fieldWitness_unique_sq s₀ starkModel sys T (569 / 1024) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1O_le_128 sys B.toBounds hB hG hC hZ (by omega)) (by positivity) hT hadv hadvS
    attempt

/-- **Knowledge soundness of the one-shard variable-arity verifier at
`FriParams.compact400KBBalanced` over `GoldilocksExt3` for a key generated from the fixed traces
`T`, with balance in the field and the stage-1 tuple determined by the openings, charging the
squeeze queries.** With the checks of an admissible key, of the numeric bounds at `L = 8`, of the
shape of the fixed traces and traces of height at most `2 ^ 28`: the probability that the
verifier accepts an attempt `(d, a)` with `a` within the bounds while the extraction is not valid
(`ExtractedOneShardFieldWitnessValidMulti`) is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ + fixedRootQueries) ^ 2
/ (2 |D|)`, `S = 1`. -/
theorem knowledge_tensorFixedMultiField_compact400KBBalanced_unique_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldWitnessValidMulti s₀ starkModel sys T (77 / 256) B l
            (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_fieldWitness_unique_sq s₀ starkModel sys T hcap (77 / 256)
    B hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 8 hB hG hC hZ
      (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hT hadv hadvS attempt

/-- **Knowledge soundness of the one-shard variable-arity verifier at
`FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, with balance in the field and the stage-1
tuple determined by the openings**: as
`knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq`, with the numeric bounds at
`L = 10` and traces of height at most `2 ^ 27`. -/
theorem knowledge_tensorFixedMultiField_ultraCompact400KBZk_unique_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldWitnessValidMulti s₀ starkModel sys T (37 / 128) B l
            (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_fieldWitness_unique_sq s₀ starkModel sys T hcap (37 / 128)
    B hplain Fp3Model.two_ne_zero hfixed hheightOk
    (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 10 hB hG hC hZ
      (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3
