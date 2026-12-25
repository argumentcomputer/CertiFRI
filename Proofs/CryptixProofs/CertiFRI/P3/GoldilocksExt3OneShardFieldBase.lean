import CryptixProofs.CertiFRI.Exec.Stark.OneShardFieldBase
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardField
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFieldMulti

/-!
# The one-shard tensor verifiers over `GoldilocksExt3` with base-field tuples

Concrete instances of the theorems of `Exec/Stark/OneShardFieldBase.lean`: the binary verifier at
the `v6` parameters (`θ = 569 / 1024`, `L = 5`) and the variable-arity verifier at the three 8-ary
presets (`compact400KBBalanced`: `θ = 77 / 256`, `L = 8`; `ultraCompact400KBZk`: `θ = 37 / 128`,
`L = 10`; `compact400KBFast`: `θ = 79 / 256`, `L = 8`), per-round error `(3 / 4) / 2 ^ 128`. Each
has the hypotheses and the bound of the corresponding theorem of
`P3/GoldilocksExt3OneShardField.lean` or `P3/GoldilocksExt3OneShardFieldMulti.lean`, on the event
that an accepted attempt fails `OneShardStatementHoldsFieldBase`.

## Main results

* `soundness_tensorFixedFieldBase_v6_569_checked_sq`
* `soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq`
* `soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq`
* `soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq`
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- `soundness_tensorFixedFieldBase_v6_569_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_tensorFixedFieldBase_v6_569_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D) (sys : System Goldilocks D)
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
            tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact (soundness_tensorFixedFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (569 / 1024) B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hbl]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hbl]; norm_num)
    (L := 5) (by rw [hbl]; norm_num) (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) hbl hqn hqpow htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 5 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard tensor batch verifier at `v6` over `GoldilocksExt3`, for a key generated from
the fixed traces `T`, with lookup balance in the field and base-field tuples, charging the
squeeze queries.** The hypotheses and the bound of `soundness_tensorFixedField_v6_569_checked_sq`;
the event is that an attempt `(d, a)` with `a` within the bounds is accepted while
`OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_tensorFixedFieldBase_v6_569_checked_sq (s₀ : D) (sys : System Goldilocks D)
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
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ starkModel sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_tensorFixedFieldBase_v6_569_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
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
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_tensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (77 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBBalanced` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field
and base-field tuples, charging the squeeze queries.** The hypotheses and the bound of
`soundness_tensorFixedMultiField_compact400KBBalanced_checked_sq`; the event is that an attempt
`(d, a)` with `a` within the bounds is accepted while `OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq (s₀ : D)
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
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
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
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_tensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (37 / 128) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.ultraCompact400KBZk` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field
and base-field tuples, charging the squeeze queries.** The hypotheses and the bound of
`soundness_tensorFixedMultiField_ultraCompact400KBZk_checked_sq`; the event is that an attempt
`(d, a)` with `a` within the bounds is accepted while `OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq (s₀ : D)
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
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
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
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_tensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (79 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
    (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num)
    (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The one-shard variable-arity tensor batch verifier at `FriParams.compact400KBFast` over
`GoldilocksExt3`, for a key generated from the fixed traces `T`, with lookup balance in the field
and base-field tuples, charging the squeeze queries.** The hypotheses and the bound of
`soundness_tensorFixedMultiField_compact400KBFast_checked_sq`; the event is that an attempt
`(d, a)` with `a` within the bounds is accepted while `OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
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
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

end Cryptix.CertiFRI.P3.GoldilocksExt3
