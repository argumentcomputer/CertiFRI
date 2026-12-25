import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFixedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShard

/-!
# Straight-line extraction for the one-shard verifier over `GoldilocksExt3` (variable arity)

Concrete instances of `knowledge_tensorFixedMulti_field_unique_sq` and
`knowledge_tensorFixedMulti_unique_sq` (`Exec/Stark/ExtractOneShardMulti.lean`) at the two `EP1`
presets of `P3/GoldilocksExt3JohnsonLogup.lean`: `FriParams.compact400KBBalanced` (agreement
`θ = 77 / 256`, list bound `L = 8`, traces of height at most `2 ^ 28`) and
`FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`, traces of height at most `2 ^ 27`). The
opening protocol has per-round error `(3 / 4) / 2 ^ 128`; the separation of the stage-1 ball at
the out-of-domain point adds `L ^ 2 · 2 ^ maxLogDegree / |Fp3| ≤ 2 ^ -150` to that round.

## Main results

* `roundErrJ1O_le_128_of`: the round errors of the refined state function for any list bound
  `L` with `L ^ 2 · 2 ^ maxLogDegree · 2 ^ 150 ≤ p ^ 3`.
* `knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq`,
  `knowledge_tensorFixedMulti_compact400KBBalanced_checked_unique_sq`,
  `knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq`,
  `knowledge_tensorFixedMulti_ultraCompact400KBZk_checked_unique_sq`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D] in
/-- **The round errors of the refined single-shard state function over `GoldilocksExt3`**: those
of `roundErrJ1_le_128`, plus at most `1 / 2 ^ 150` for the separation of the stage-1 ball. -/
theorem roundErrJ1O_le_128_of (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hB : 4 * 2 ^ 128 * (L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hS : L * L * 2 ^ sys.maxLogDegree * 2 ^ 150 ≤ Goldilocks.order ^ 3) (i : ℕ) :
    roundErrJ1O starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 128) i ≤
      (3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150 := by
  unfold roundErrJ1O
  refine add_le_add (roundErrJ1_le_128 sys B L hB hG hC hZ i) ?_
  split_ifs
  · have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
      rw [Fp3Model.card_fp3Model, Nat.cast_pow]
    have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
      rw [← hcard]; exact_mod_cast Fintype.card_pos
    have hS' : (L : ℝ) * L * ((2 ^ sys.maxLogDegree : ℕ) : ℝ) * 2 ^ 150 ≤
        (Goldilocks.order : ℝ) ^ 3 := by
      exact_mod_cast hS
    rw [hcard]
    have h1 : (L : ℝ) * ((L : ℝ) * (((2 ^ sys.maxLogDegree : ℕ) : ℝ) /
        (Goldilocks.order : ℝ) ^ 3)) = (L : ℝ) * L * ((2 ^ sys.maxLogDegree : ℕ) : ℝ) /
          (Goldilocks.order : ℝ) ^ 3 := by
      ring
    rw [h1, div_le_div_iff₀ hP (by positivity)]
    linarith
  · positivity

omit [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D] in
/-- The separation check of `roundErrJ1O_le_128_of` at a list bound `L` and a bound `m` on the
log trace height, when `L ^ 2 · 2 ^ m · 2 ^ 150 ≤ p ^ 3`. -/
theorem sepBound_of_le {sys : System Goldilocks D} {L m : ℕ} (hm : sys.maxLogDegree ≤ m)
    (h : L * L * 2 ^ m * 2 ^ 150 ≤ Goldilocks.order ^ 3) :
    L * L * 2 ^ sys.maxLogDegree * 2 ^ 150 ≤ Goldilocks.order ^ 3 :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm))).trans
    h

/-- **Knowledge soundness of the one-shard variable-arity verifier at
`FriParams.compact400KBBalanced` over `GoldilocksExt3` for a key generated from the fixed traces
`T`, with balance in the field and the stage-1 tuple determined by the openings, charging the
squeeze queries.** With the checks of an admissible key, of the numeric bounds at `L = 8`, of the
shape of the fixed traces and traces of height at most `2 ^ 28`: the probability that the
verifier accepts an attempt `(d, a)` with `a` within the bounds while the extraction is not valid
(`ExtractedOneShardFieldValidMulti`) is at most
`(Qs + S · shardQ) · ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (Q + S · shardQ + fixedRootQueries) ^ 2
/ (2 |D|)`, `S = 1`. -/
theorem knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq (s₀ : D)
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
          ¬ ExtractedOneShardFieldValidMulti s₀ starkModel sys T (77 / 256) l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_field_unique_sq s₀ starkModel sys T hcap (77 / 256)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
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
`FriParams.compact400KBBalanced` over `GoldilocksExt3` for the statement of one shard**: as
`knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq`, with the check of integer
balance for one shard and claims and messages that pass `statementOk`; the extracted family
witnesses `OneShardStatementHolds` (`ExtractedOneShardValidMulti`). -/
theorem knowledge_tensorFixedMulti_compact400KBBalanced_checked_unique_sq (s₀ : D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ ExtractedOneShardValidMulti s₀ starkModel sys T (77 / 256) B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_unique_sq s₀ starkModel sys T hcap (77 / 256) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 8 hB hG hC hZ
      (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hkey hT hadv hadvS attempt

/-- **Knowledge soundness of the one-shard variable-arity verifier at
`FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, with balance in the field and the stage-1
tuple determined by the openings**: as
`knowledge_tensorFixedMulti_compact400KBBalanced_field_unique_sq`, with the numeric bounds at
`L = 10` and traces of height at most `2 ^ 27`. -/
theorem knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq (s₀ : D)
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
          ¬ ExtractedOneShardFieldValidMulti s₀ starkModel sys T (37 / 128) l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_field_unique_sq s₀ starkModel sys T hcap (37 / 128)
    B.toBounds hplain Fp3Model.two_ne_zero hfixed hheightOk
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

/-- **Knowledge soundness of the one-shard variable-arity verifier at
`FriParams.ultraCompact400KBZk` over `GoldilocksExt3` for the statement of one shard**: as
`knowledge_tensorFixedMulti_ultraCompact400KBZk_field_unique_sq`, with the check of integer
balance for one shard and claims and messages that pass `statementOk`. -/
theorem knowledge_tensorFixedMulti_ultraCompact400KBZk_checked_unique_sq (s₀ : D)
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
        (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ ExtractedOneShardValidMulti s₀ starkModel sys T (37 / 128) B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) *
          ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have := fp3Model_charP
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact knowledge_tensorFixedMulti_unique_sq s₀ starkModel sys T hcap (37 / 128) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1O_le_128_of sys B.toBounds 10 hB hG hC hZ
      (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
    (by positivity) hkey hT hadv hadvS attempt

end Cryptix.CertiFRI.P3.GoldilocksExt3
