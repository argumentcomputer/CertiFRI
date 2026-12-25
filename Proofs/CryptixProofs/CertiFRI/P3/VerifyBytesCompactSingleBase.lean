import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleEp1
import CryptixProofs.CertiFRI.Exec.Stark.SingleMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedBase
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# Random-oracle soundness of the compact single-proof verifier with base-field traces

The counterparts for the compact single-proof verifier (`Profile.verifyCompactSingleBytesOf`,
`P3/VerifyBytesCompactSingleEp1.lean`) of `P3/VerifyBytesUnpinnedMultiBase.lean`, at the three
8-ary presets `compact400KBBalanced`, `ultraCompact400KBZk` and `compact400KBFast`. Each theorem
has the hypotheses and the bound of the corresponding theorem of
`P3/VerifyBytesCompactSingleEp1.lean` (plus `Admissible.constraintsPlainOk` for the plain forms,
and the integer-balance check of one shard `oneShardBalanceKeyOk` with the statement checks of the
profile for the integer forms), on the event that an accepted proof fails the same statement of
one shard with base-field tuples (`Exec/Stark/OneShardStatementBase.lean`).

With `N = byteBatchQueries q 1`, `N_T = fixedRootQueries` (`0` without fixed traces),
`SQ = shardQueriesPrunedSponge`, `c = 12`, `M₀ = (N_T + Q) + (N_T + N)`, the bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

## Main results

* `soundness_singleTensorFixedMultiFieldBase_<preset>_checked_sq`,
  `soundness_singleNoFixedFieldBase_<preset>_checked_sq`: the ideal-model single-proof bounds on
  the events that an accepted proof fails `OneShardStatementHoldsFieldBase`, for a generated key
  (`Exec/Stark/SingleMultiBase.lean`) and for a system without preprocessed indices.
* `verifyCompactSingleBytes_keyed_good_of_ideal`, `verifyCompactSingleBytes_noFixed_good_of_ideal`:
  the byte-level bound of the event that an accepted proof fails a statement `Good`, from an
  ideal-model bound of the single-proof verifier for `Good`.
* `oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf`,
  `oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf` and their `_key` forms: on an
  accepted proof, the base-field statement gives the plain statements with base-field tables.
* `verifyCompactSingleBytes_soundness_<preset>_keyed_field_base`, `_keyed_plain_field_base`,
  `_keyed_plain_base`, `_noFixed_field_base`, `_noFixed_plain_field_base`,
  `_noFixed_plain_base`, `_imported_plain_base`, for `ep1Balanced`, `ep1UltraZk` and `ep1Fast`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

/-- **Outside the single-proof violation event, the base-field statement holds**, for a system
without preprocessed indices: a tuple of the Johnson ball of the proof, under the base-field rows
of the log, satisfying the constraints and balance in the field gives
`OneShardStatementHoldsFieldBase` for the empty fixed traces, when the top height exists in the
field and `1 < θ · 2 ^ lb`. -/
theorem oneShardStatementHoldsFieldBase_of_not_violatesSingle {B : BatchBounds}
    {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {θ : ℝ} (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest} (hpre : PreOk sys B.toBounds a.preamble)
    {s₀ : Digest} {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f a) :
    OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B a.preamble :=
  oneShardStatementHoldsFieldBase_of_shardSound hheightOk htwo hθ hpre rfl
    (Classical.not_not.mp h) fun _ _ i hfix => by
      rw [preprocessedIndices_getD_eq_none hnf] at hfix
      exact absurd hfix (by simp)

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- `soundness_singleTensorFixedMultiFieldBase_compact400KBBalanced_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleTensorFixedMultiFieldBase_compact400KBBalanced_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_singleTensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (77 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge
    hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBBalanced` over `GoldilocksExt3`, for
a key generated from the fixed traces `T`, with lookup balance in the field and base-field
tuples, charging the squeeze queries.** The hypotheses and the bound of
`soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq`; the event is that an attempt
`(d, a)` with `a` within the bounds is accepted while `OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_singleTensorFixedMultiFieldBase_compact400KBBalanced_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_singleTensorFixedMultiFieldBase_compact400KBBalanced_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_singleNoFixedFieldBase_compact400KBBalanced_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleNoFixedFieldBase_compact400KBBalanced_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  obtain ⟨-, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  refine (prob_mono ?_ _ _).trans
    ((soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBBalanced_checked_sqWith (qlog := qlog)) s₀ sys B hfri hadm hnum
      hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsFieldBase_of_not_violatesSingle hnf hheightOk
      (by rw [hlb]; exact htwo.trans (by decide)) (θ := 77 / 256) (by rw [hlb]; norm_num)
      ((preOk_of_verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog)) s₀ starkModel sys B.toBounds hacc hcov
        hshards1.ge) (fun h => h hv))⟩

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBBalanced` over `GoldilocksExt3`, for
a system without preprocessed indices, with lookup balance in the field and base-field tuples,
charging the squeeze queries.** The hypotheses and the bound of
`soundness_singleNoFixedField_compact400KBBalanced_checked_sq`; the event is that a proof within the bounds is
accepted while its preamble fails `OneShardStatementHoldsFieldBase` for the empty fixed traces. -/
theorem soundness_singleNoFixedFieldBase_compact400KBBalanced_checked_sq (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) :=
  soundness_singleNoFixedFieldBase_compact400KBBalanced_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (B := B) (hfri := hfri) (hadm := hadm) (hnf := hnf) (hnum := hnum) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_singleTensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleTensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_singleTensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (37 / 128) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge
    hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d) hfri
      hcap htwo v hs)
    (roundErrJ1_le_128 sys B.toBounds 10 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, for
a key generated from the fixed traces `T`, with lookup balance in the field and base-field
tuples, charging the squeeze queries.** The hypotheses and the bound of
`soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq`; the event is that an attempt
`(d, a)` with `a` within the bounds is accepted while `OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_singleTensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_singleTensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_singleNoFixedFieldBase_ultraCompact400KBZk_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleNoFixedFieldBase_ultraCompact400KBZk_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  obtain ⟨-, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  refine (prob_mono ?_ _ _).trans
    ((soundness_verifyTensorMultiArityPrunedSpongeJ1_ultraCompact400KBZk_checked_sqWith (qlog := qlog)) s₀ sys B hfri hadm hnum
      hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsFieldBase_of_not_violatesSingle hnf hheightOk
      (by rw [hlb]; exact htwo.trans (by decide)) (θ := 37 / 128) (by rw [hlb]; norm_num)
      ((preOk_of_verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog)) s₀ starkModel sys B.toBounds hacc hcov
        hshards1.ge) (fun h => h hv))⟩

/-- **The variable-arity single-proof verifier at `FriParams.ultraCompact400KBZk` over `GoldilocksExt3`, for
a system without preprocessed indices, with lookup balance in the field and base-field tuples,
charging the squeeze queries.** The hypotheses and the bound of
`soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq`; the event is that a proof within the bounds is
accepted while its preamble fails `OneShardStatementHoldsFieldBase` for the empty fixed traces. -/
theorem soundness_singleNoFixedFieldBase_ultraCompact400KBZk_checked_sq (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 31)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) :=
  soundness_singleNoFixedFieldBase_ultraCompact400KBZk_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (B := B) (hfri := hfri) (hadm := hadm) (hnf := hnf) (hnum := hnum) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_singleTensorFixedMultiFieldBase_compact400KBFast_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleTensorFixedMultiFieldBase_compact400KBFast_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact (soundness_singleTensorFixedMultiFieldBase_sqWith (qlog := qlog)) s₀ starkModel sys T (79 / 256) hcap B hplain
    Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1.ge
    hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity) hfslots hslots
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
    (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d) hfri
      hcap v hs)
    (roundErrJ1_le_128 sys B.toBounds 8 hB hG hC hZ) (by positivity) hT hadv hadvS attempt

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBFast` over `GoldilocksExt3`, for
a key generated from the fixed traces `T`, with lookup balance in the field and base-field
tuples, charging the squeeze queries.** The hypotheses and the bound of
`soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq`; the event is that an attempt
`(d, a)` with `a` within the bounds is accepted while `OneShardStatementHoldsFieldBase` fails. -/
theorem soundness_singleTensorFixedMultiFieldBase_compact400KBFast_checked_sq (s₀ : D)
    (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hT : fixedTraceOk sys T = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1).2 ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ starkModel sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_singleTensorFixedMultiFieldBase_compact400KBFast_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (T := T) (B := B) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hT := hT) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

/-- `soundness_singleNoFixedFieldBase_compact400KBFast_checked_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleNoFixedFieldBase_compact400KBFast_checked_sqWith {qlog : Stark.Circuit Goldilocks → ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) := by
  intro hcap
  obtain ⟨-, hheightOk, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  refine (prob_mono ?_ _ _).trans
    ((soundness_verifyTensorMultiArityPrunedSpongeJ1_compact400KBFast_checked_sqWith (qlog := qlog)) s₀ sys B hfri hadm hnum
      hshards1 htwo hfslots hslots hwidth hadv hadvS attempt)
  rintro out l ⟨f, hf, hacc, hcov, hnot⟩
  exact ⟨f, hf, hacc, hcov, fun hv =>
    hnot (oneShardStatementHoldsFieldBase_of_not_violatesSingle hnf hheightOk
      (by rw [hlb]; exact htwo.trans (by decide)) (θ := 79 / 256) (by rw [hlb]; norm_num)
      ((preOk_of_verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog)) s₀ starkModel sys B.toBounds hacc hcov
        hshards1.ge) (fun h => h hv))⟩

/-- **The variable-arity single-proof verifier at `FriParams.compact400KBFast` over `GoldilocksExt3`, for
a system without preprocessed indices, with lookup balance in the field and base-field tuples,
charging the squeeze queries.** The hypotheses and the bound of
`soundness_singleNoFixedField_compact400KBFast_checked_sq`; the event is that a proof within the bounds is
accepted while its preamble fails `OneShardStatementHoldsFieldBase` for the empty fixed traces. -/
theorem soundness_singleNoFixedFieldBase_compact400KBFast_checked_sq (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true) (hshards1 : B.shards = 1)
    (htwo : sys.maxLogDegree + 4 ≤ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)
      A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            CoveredPruned B.toBounds (attempt out.1) ∧
            ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) B
              (attempt out.1).preamble)
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card Digest) :=
  soundness_singleNoFixedFieldBase_compact400KBFast_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (sys := sys) (B := B) (hfri := hfri) (hadm := hadm) (hnf := hnf) (hnum := hnum) (hshards1 := hshards1) (htwo := htwo) (hfslots := hfslots) (hslots := hslots) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS) (attempt := attempt)

end Cryptix.CertiFRI.P3.GoldilocksExt3

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteFaithful ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedNoFixed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesUnpinnedBase

/-! ## What acceptance gives -/

/-- `preOk_of_singleCheckOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem preOk_of_singleCheckOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} (hma : P.multiArity = true)
    (hshards1 : P.bounds.shards = 1) {G : DomainSep.KeyedInput → Digest} {key : Key}
    {sys : System Goldilocks Digest} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof = true) :
    PreOk sys P.bounds.toBounds a.preamble := by
  have hcov := (singleCovered_of_singleCheckOfWith (qlog := qlog)) h
  simp only [Profile.singleCheckOfWith, Profile.verifySingleOfWith, hma, ↓reduceIte,
    Bool.and_eq_true] at h
  have hshape : shapeOkWith qlog sys a.proof = true := by
    have h2 := h.2
    simp only [Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at h2
    exact h2.1.1
  have hhdr := (headerOk_of_shapeOkSWith (qlog := qlog)) sys P.bounds.toBounds hshape hcov.claims hcov.claim_len
  have hshards : 1 ≤ P.bounds.toBounds.shards := by
    simp only [BatchBounds.toBounds, hshards1, le_refl]
  exact ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
    Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩

/-- **The preamble of a single proof accepted by the single check of a one-shard variable-arity
profile is within the bounds**: its one header passes the header check, by the shape check of the
verifier. -/
theorem preOk_of_singleCheckOf {P : Profile} (hma : P.multiArity = true)
    (hshards1 : P.bounds.shards = 1) {G : DomainSep.KeyedInput → Digest} {key : Key}
    {sys : System Goldilocks Digest} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : P.singleCheckOf G key sys a.claims a.proof = true) :
    PreOk sys P.bounds.toBounds a.preamble :=
  preOk_of_singleCheckOfWith (qlog := Stark.quotientLog) (hma := hma) (hshards1 := hshards1) (h := h)

/-- **An accepted compact single proof for a key with system `sys`, with the statement checks of
the profile on, has claims that pass `statementOk`**, with no messages. -/
theorem statementOk_of_verifyCompactSingleBytesOf {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hstmt : P.statementChecks = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes = true) :
    Model.statementOk sys
      (Model.preambleClaims (compactSingleOf key.compactShape claimsBytes compactBytes).preamble)
      (compactSingleOf key.compactShape claimsBytes compactBytes).preamble.messages = true := by
  obtain ⟨-, -, hadmit⟩ := verifyCompactSingleBytesOf_singleCheck hk hs hacc
  rw [preambleClaims_single]
  exact Profile.statementAdmitted_spec hadmit hstmt

/-! ## The plain statements from the field statement, on an accepted proof -/

/-- `oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys T P.bounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble := by
  obtain ⟨-, hchk, -⟩ := (verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog)) (hdec d) (hsys d) hacc
  rw [compactShape_keyWith] at hchk
  have hpre := (preOk_of_singleCheckOfWith (qlog := qlog)) hma hshards1 hchk
  exact BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) h hplainC hT
    ((heights_of_verifyCompactSingleBytesOfWith (qlog := qlog)) hma hdec hsys hacc)
    (twoAdic_of_toSystem_preOk (hsys d) hpre)

/-- **On an accepted compact single proof for a generated key, the base-field statement gives the
plain base-field statement**: for a key whose constraints pass `Admissible.constraintsPlainOk`,
`OneShardStatementHoldsFieldBase` gives `OneShardStatementHoldsFieldPlainBase`. The heights of the
fixed traces and the two-adic heights are read off the verifier. -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys T P.bounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble :=
  oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith (qlog := Stark.quotientLog) (hshards1 := hshards1) (hma := hma) (hdec := hdec) (hsys := hsys) (hT := hT) (hplainC := hplainC) (hacc := hacc) (h := h)

/-- **On an accepted compact single proof for a generated key, with the integer-balance check of
one shard and the statement checks of the profile, the base-field statement gives the plain
base-field statement with integer balance.** -/
theorem oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hT : fixedTraceOk sys T = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys T P.bounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble) :
    OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble := by
  have := fp3Model_charP
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck (hdec d) (hsys d) hacc
  rw [compactShape_keyWith] at hchk
  have hpre := preOk_of_singleCheckOf hma hshards1 hchk
  have hst := statementOk_of_verifyCompactSingleBytesOf (hdec d) (hsys d) hstmt hacc
  rw [statementOk_withFixedCommit, compactShape_keyWith] at hst
  exact BatchStatementHoldsBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl)
    (BatchStatementHoldsFieldBase.toInt h hkey hst) hplainC hT
    (heights_of_verifyCompactSingleBytesOf hma hdec hsys hacc)
    (twoAdic_of_toSystem_preOk (hsys d) hpre)

/-- `oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_key`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {k : Key} {sys : System Goldilocks Digest} (hw : k.wireOk = true)
    (hdec : decodeKey (encodeKey k) = some k) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
      (compactSingleOf k.compactShape claimsBytes compactBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
      P.bounds (compactSingleOf k.compactShape claimsBytes compactBytes).preamble := by
  obtain ⟨-, hchk, -⟩ := (verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog)) hdec hks hacc
  have hpre := (preOk_of_singleCheckOfWith (qlog := qlog)) hma hshards1 hchk
  exact BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) h hplainC
    (fixedTraceOk_emptyTrace_of_toSystem hw hks hnf) ((heights_of_singleCheckOfWith (qlog := qlog)) hma hchk)
    (twoAdic_of_toSystem_preOk hks hpre)

/-- **On an accepted compact single proof for a key without fixed traces, the base-field
statement gives the plain base-field statement** with lookup balance in the field. -/
theorem oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_key {P : Profile}
    {k : Key} {sys : System Goldilocks Digest} (hw : k.wireOk = true)
    (hdec : decodeKey (encodeKey k) = some k) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
      (compactSingleOf k.compactShape claimsBytes compactBytes).preamble) :
    OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
      P.bounds (compactSingleOf k.compactShape claimsBytes compactBytes).preamble :=
  oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith (qlog := Stark.quotientLog) (hw := hw) (hdec := hdec) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hma := hma) (hplainC := hplainC) (hacc := hacc) (h := h)

/-- **On an accepted compact single proof for a key without fixed traces, with the
integer-balance check of one shard and the statement checks of the profile, the base-field
statement gives the plain base-field statement with integer balance.** -/
theorem oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf_key {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (hw : k.wireOk = true)
    (hdec : decodeKey (encodeKey k) = some k) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes = true)
    (h : OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
      (compactSingleOf k.compactShape claimsBytes compactBytes).preamble) :
    OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
      P.bounds (compactSingleOf k.compactShape claimsBytes compactBytes).preamble := by
  have := fp3Model_charP
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  have hpre := preOk_of_singleCheckOf hma hshards1 hchk
  have hst := statementOk_of_verifyCompactSingleBytesOf hdec hks hstmt hacc
  exact BatchStatementHoldsBase.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl)
    (BatchStatementHoldsFieldBase.toInt h hkey hst) hplainC
    (fixedTraceOk_emptyTrace_of_toSystem hw hks hnf) (heights_of_singleCheckOf hma hchk)
    (twoAdic_of_toSystem_preOk hks hpre)

/-- `verifyCompactSingleBytesOf_congr_key`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytesOf_congr_keyWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b) (claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesOfWith (qlog := qlog) G a claimsBytes compactBytes =
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G b claimsBytes compactBytes := by
  unfold Profile.verifyCompactSingleBytesOfWith
  rw [h]

/-- The compact single-proof verifier reads the key bytes only through `decodeKey`. -/
theorem verifyCompactSingleBytesOf_congr_key {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b) (claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesOf G a claimsBytes compactBytes =
      P.verifyCompactSingleBytesOf G b claimsBytes compactBytes :=
  verifyCompactSingleBytesOf_congr_keyWith (qlog := Stark.quotientLog) (h := h) (claimsBytes := claimsBytes) (compactBytes := compactBytes)

/-! ## The generic forms -/

/-- `verifyCompactSingleBytes_keyed_good_of_ideal`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_keyed_good_of_idealWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ Good (attempt out.1).2.preamble)
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ Good (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  have hc1 : c = 12 := by simp only [c]; omega
  rw [hN1, hSQ1, hc1]
  clear hN1 hSQ1 hc1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedSingleTranscriptSimulationSqMWith (qlog := qlog) (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
      (output p.2).2)
  let E : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    ¬ Good a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2 = true) ∧
        ¬ Good (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
            (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, -⟩ :=
      (fixedSingleCheckOf_of_verifyCompactSingleBytesOfWith (qlog := qlog)) P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false, add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg 12 (NT + N₁) (NT + Q))
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => CoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckOfWith, Bool.and_eq_true] at h
      exact ⟨(singleCovered_of_singleCheckOfWith (qlog := qlog)) h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N₁)) + SQ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **One-shard byte-level soundness of the compact single-proof verifier for generated keys, from
the ideal-model bound**, for any statement `Good` of the preamble: the bound of
`verifyCompactSingleBytes_keyed_field_of_ideal` on the event that `verifyCompactSingleBytesOf`
accepts the generated key with the adversary's output while the preamble of the decoded attempt
fails `Good`, from the bound `hideal` of the event that the ideal single-proof verifier for the
key generated from `T` accepts an attempt within the bounds failing `Good`. -/
theorem verifyCompactSingleBytes_keyed_good_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ Good (attempt out.1).2.preamble)
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ Good (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_good_of_idealWith (qlog := Stark.quotientLog) (Good := Good) (hw := hw) (hck := hck) (hks := hks) (hshards1 := hshards1) (hma := hma) (hcapP := hcapP) (hnum := hnum) (s₀ := s₀) (hideal := hideal)

/-- `verifyCompactSingleBytes_noFixed_good_of_ideal`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_noFixed_good_of_idealWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hcapP : 0 < P.fri.maxLogArity)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) =
                  true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1) ∧
                ¬ Good (attempt out.1).preamble)
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
              (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ Good (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  have hc1 : c = 12 := by simp only [c]; omega
  rw [hN1, hSQ1, hc1]
  clear hN1 hSQ1 hc1
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    singleTranscriptSimulationSqWith (qlog := qlog) (key := k) (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) hma hNp (le_max_left _ _) le_rfl s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      exact hf ((verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog)) hdec hks hacc).1
    · rw [prob_false, add_assoc]
      exact add_nonneg (add_nonneg (by positivity) (by positivity))
        (hybridLoss_nonneg 12 N₁ Q)
  let E : SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a => ¬ Good a.preamble
  have hmain := (prob_byteExperimentSingle_leWith (qlog := qlog)) (hf ▸ hcapP) hv hfaith S hsq E
    (fun Q Qs => (Qs + SQ₁ : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((Q + SQ₁ : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest))
    (fun hadv hadvS attempt => hideal hf hadv hadvS attempt) (adv (encodeKey k)) (hadv _)
    fun a => compactSingleOf k.compactShape (output a).1 (output a).2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact ((verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog)) hdec hks hacc).2.1
  · rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm]
    refine (add_le_add (add_le_add ?_ le_rfl) le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
    have hx : (0 : ℝ) ≤ ((5 * (Q + N₁) + SQ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **One-shard byte-level soundness of the compact single-proof verifier for a key given to the
adversary, from the ideal-model bound**, for any statement `Good` of the preamble: the bound of
`verifyCompactSingleBytes_noFixed_field_of_ideal` on the event that `verifyCompactSingleBytesOf`
accepts `k` with the adversary's output while the preamble of the decoded attempt fails `Good`,
from the bound `hideal` of the event that the ideal single-proof verifier of `sys` accepts a proof
within the bounds failing `Good`. -/
theorem verifyCompactSingleBytes_noFixed_good_of_ideal {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hcapP : 0 < P.fri.maxLogArity)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1) ∧
                ¬ Good (attempt out.1).preamble)
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
              (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ Good (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_noFixed_good_of_idealWith (qlog := Stark.quotientLog) (Good := Good) (hw := hw) (hck := hck) (hks := hks) (hshards1 := hshards1) (hma := hma) (hcapP := hcapP) (hNp := hNp) (s₀ := s₀) (hideal := hideal)

/-! ## `FriParams.compact400KBBalanced` -/

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_keyed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide)
    hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleTensorFixedMultiFieldBase_compact400KBBalanced_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field and base-field tuples, at `FriParams.compact400KBBalanced`.** The
hypotheses and the bound of `verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field`; the event is
that `verifyCompactSingleBytesOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the preamble of the decoded attempt does not satisfy
`OneShardStatementHoldsFieldBase` for `T`: every coordinate (fixed, main and stage-2) of every
tuple of the field statement of one shard has Goldilocks coefficients. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_baseWith (qlog := qlog)) hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith (qlog := qlog)) hshards1
        (multiArity_of_compact400KBBalanced hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field, at `FriParams.compact400KBBalanced`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field`, on the event that an accepted proof
fails `OneShardStatementHoldsFieldPlainBase` for `T` (tables `row → column → Goldilocks` equal to
`T` on the fixed columns, every zero vanishing on every row in `ZMod p`, lookup balance in the
field). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance, at `FriParams.compact400KBBalanced`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses of `verifyCompactSingleBytes_soundness_ep1Balanced_keyed`
(with the integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of
the profile), on the event that an accepted proof fails `OneShardStatementHoldsPlainBase` for
`T`: base-field tables whose lookup messages are balanced message by message over the integers.
Same bound as `verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf hshards1
        (multiArity_of_compact400KBBalanced hfri) hdec hsys hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_noFixed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre)
    hw hck hks hshards1 (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleNoFixedFieldBase_compact400KBBalanced_checked_sqWith (qlog := qlog)) s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with lookup balance in the field and base-field tuples, at `FriParams.compact400KBBalanced`.** The hypotheses
and the bound of `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field`; the event is that
`verifyCompactSingleBytesOf` accepts `k`, given to the adversary, with the adversary's claims and
compact proof while the preamble of the decoded attempt does not satisfy
`OneShardStatementHoldsFieldBase` for the empty fixed traces. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_baseWith (qlog := qlog)) hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith (qlog := qlog)) hw hdec hks hnf
        hshards1 (multiArity_of_compact400KBBalanced hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the field,
at `FriParams.compact400KBBalanced`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses and the bound of `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field`, on the
event that an accepted proof fails `OneShardStatementHoldsFieldPlainBase` for the empty fixed
traces. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance, at
`FriParams.compact400KBBalanced`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses of `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field` with the
integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of the
profile, on the event that an accepted proof fails `OneShardStatementHoldsPlainBase` for the
empty fixed traces. Same bound as `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf_key hw hdec hks hnf
        hshards1 (multiArity_of_compact400KBBalanced hfri) hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **One-shard soundness of `Profile.verifyCompactSingleBytes` for an imported key at
`FriParams.compact400KBBalanced`, from runnable checks, with base-field tables.** Let `vkBytes` decode to a
key `k` that fits the wire format, passes its checks and describes the system `sys` without
stage-1 pinning, let `T` pass the shape check, and let the commitment of `k` be the single root
`FixedKeygen.fixedRoot sys T`, the keyed BLAKE3 root of the low-degree extensions of `T`. Let
`sys` and the profile pass the checks of `verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base`.
Then `k` is the key that key generation from `T` produces against keyed BLAKE3; on every run of the
experiment whose final log agrees with keyed BLAKE3 the generated key is `k`; the verifier reads
`vkBytes` as the bytes of `k`; and the bound of
`verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base` holds for the experiment that generates
the key from `T`, on the event that an accepted proof fails `OneShardStatementHoldsPlainBase`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c p =>
    verifyCompactSingleBytesOf_congr_key (hdec.trans hdec'.symm) c p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum hkey
      hstmt hplainC s₀

/-! ## `FriParams.ultraCompact400KBZk` -/

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_keyed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide)
    hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleTensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field and base-field tuples, at `FriParams.ultraCompact400KBZk`.** The
hypotheses and the bound of `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field`; the event is
that `verifyCompactSingleBytesOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the preamble of the decoded attempt does not satisfy
`OneShardStatementHoldsFieldBase` for `T`: every coordinate (fixed, main and stage-2) of every
tuple of the field statement of one shard has Goldilocks coefficients. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_baseWith (qlog := qlog)) hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith (qlog := qlog)) hshards1
        (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field, at `FriParams.ultraCompact400KBZk`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field`, on the event that an accepted proof
fails `OneShardStatementHoldsFieldPlainBase` for `T` (tables `row → column → Goldilocks` equal to
`T` on the fixed columns, every zero vanishing on every row in `ZMod p`, lookup balance in the
field). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance, at `FriParams.ultraCompact400KBZk`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses of `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed`
(with the integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of
the profile), on the event that an accepted proof fails `OneShardStatementHoldsPlainBase` for
`T`: base-field tables whose lookup messages are balanced message by message over the integers.
Same bound as `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf hshards1
        (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_noFixed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre)
    hw hck hks hshards1 (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleNoFixedFieldBase_ultraCompact400KBZk_checked_sqWith (qlog := qlog)) s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with lookup balance in the field and base-field tuples, at `FriParams.ultraCompact400KBZk`.** The hypotheses
and the bound of `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field`; the event is that
`verifyCompactSingleBytesOf` accepts `k`, given to the adversary, with the adversary's claims and
compact proof while the preamble of the decoded attempt does not satisfy
`OneShardStatementHoldsFieldBase` for the empty fixed traces. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_baseWith (qlog := qlog)) hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith (qlog := qlog)) hw hdec hks hnf
        hshards1 (multiArity_of_ultraCompact400KBZk hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the field,
at `FriParams.ultraCompact400KBZk`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses and the bound of `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field`, on the
event that an accepted proof fails `OneShardStatementHoldsFieldPlainBase` for the empty fixed
traces. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance, at
`FriParams.ultraCompact400KBZk`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses of `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field` with the
integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of the
profile, on the event that an accepted proof fails `OneShardStatementHoldsPlainBase` for the
empty fixed traces. Same bound as `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf_key hw hdec hks hnf
        hshards1 (multiArity_of_ultraCompact400KBZk hfri) hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **One-shard soundness of `Profile.verifyCompactSingleBytes` for an imported key at
`FriParams.ultraCompact400KBZk`, from runnable checks, with base-field tables.** Let `vkBytes` decode to a
key `k` that fits the wire format, passes its checks and describes the system `sys` without
stage-1 pinning, let `T` pass the shape check, and let the commitment of `k` be the single root
`FixedKeygen.fixedRoot sys T`, the keyed BLAKE3 root of the low-degree extensions of `T`. Let
`sys` and the profile pass the checks of `verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base`.
Then `k` is the key that key generation from `T` produces against keyed BLAKE3; on every run of the
experiment whose final log agrees with keyed BLAKE3 the generated key is `k`; the verifier reads
`vkBytes` as the bytes of `k`; and the bound of
`verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base` holds for the experiment that generates
the key from `T`, on the event that an accepted proof fails `OneShardStatementHoldsPlainBase`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c p =>
    verifyCompactSingleBytesOf_congr_key (hdec.trans hdec'.symm) c p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum hkey
      hstmt hplainC s₀

/-! ## `FriParams.compact400KBFast` -/

/-- `verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_keyed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre)
    (Key.wireOk_spec hw) hck hks hshards1 (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide)
    hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleTensorFixedMultiFieldBase_compact400KBFast_checked_sqWith (qlog := qlog)) s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field and base-field tuples, at `FriParams.compact400KBFast`.** The
hypotheses and the bound of `verifyCompactSingleBytes_soundness_ep1Fast_keyed_field`; the event is
that `verifyCompactSingleBytesOf` accepts the generated key with the adversary's output, against
an oracle agreeing with the final log, while the preamble of the decoded attempt does not satisfy
`OneShardStatementHoldsFieldBase` for `T`: every coordinate (fixed, main and stage-2) of every
tuple of the field statement of one shard has Goldilocks coefficients. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_baseWith (qlog := qlog)) hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOfWith (qlog := qlog)) hshards1
        (multiArity_of_compact400KBFast hfri) hdec hsys hT hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field, at `FriParams.compact400KBFast`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field`, on the event that an accepted proof
fails `OneShardStatementHoldsFieldPlainBase` for `T` (tables `row → column → Goldilocks` equal to
`T` on the fixed columns, every zero vanishing on every row in `ZMod p`, lookup balance in the
field). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and integer lookup
balance, at `FriParams.compact400KBFast`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses of `verifyCompactSingleBytes_soundness_ep1Fast_keyed`
(with the integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of
the profile), on the event that an accepted proof fails `OneShardStatementHoldsPlainBase` for
`T`: base-field tables whose lookup messages are balanced message by message over the integers.
Same bound as `verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base hw hck hks hT hshards1 hfri hadm
      hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf hshards1
        (multiArity_of_compact400KBFast hfri) hdec hsys hT hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  (verifyCompactSingleBytes_noFixed_good_of_idealWith (qlog := qlog))
    (fun pre => OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre)
    hw hck hks hshards1 (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      (soundness_singleNoFixedFieldBase_compact400KBFast_checked_sqWith (qlog := qlog)) s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with lookup balance in the field and base-field tuples, at `FriParams.compact400KBFast`.** The hypotheses
and the bound of `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field`; the event is that
`verifyCompactSingleBytesOf` accepts `k`, given to the adversary, with the adversary's claims and
compact proof while the preamble of the decoded attempt does not satisfy
`OneShardStatementHoldsFieldBase` for the empty fixed traces. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (s₀ := s₀)

/-- `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    (verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_baseWith (qlog := qlog)) hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      (oneShardStatementHoldsFieldPlainBase_of_verifyCompactSingleBytesOf_keyWith (qlog := qlog)) hw hdec hks hnf
        hshards1 (multiArity_of_compact400KBFast hfri) hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with every constraint enforced on every row of base-field tables and lookup balance in the field,
at `FriParams.compact400KBFast`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses and the bound of `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field`, on the
event that an accepted proof fails `OneShardStatementHoldsFieldPlainBase` for the empty fixed
traces. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_baseWith (qlog := Stark.quotientLog) (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hshards1 := hshards1) (hfri := hfri) (hadm := hadm) (hnum := hnum) (hplainC := hplainC) (s₀ := s₀)

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed traces,
with every constraint enforced on every row of base-field tables and integer lookup balance, at
`FriParams.compact400KBFast`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
hypotheses of `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field` with the
integer-balance check of one shard `oneShardBalanceKeyOk` and the statement checks of the
profile, on the event that an accepted proof fails `OneShardStatementHoldsPlainBase` for the
empty fixed traces. Same bound as `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base hw hck hks hnf hshards1 hfri
      hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      oneShardStatementHoldsPlainBase_of_verifyCompactSingleBytesOf_key hw hdec hks hnf
        hshards1 (multiArity_of_compact400KBFast hfri) hkey hstmt hplainC hG.2 hS)⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **One-shard soundness of `Profile.verifyCompactSingleBytes` for an imported key at
`FriParams.compact400KBFast`, from runnable checks, with base-field tables.** Let `vkBytes` decode to a
key `k` that fits the wire format, passes its checks and describes the system `sys` without
stage-1 pinning, let `T` pass the shape check, and let the commitment of `k` be the single root
`FixedKeygen.fixedRoot sys T`, the keyed BLAKE3 root of the low-degree extensions of `T`. Let
`sys` and the profile pass the checks of `verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base`.
Then `k` is the key that key generation from `T` produces against keyed BLAKE3; on every run of the
experiment whose final log agrees with keyed BLAKE3 the generated key is `k`; the verifier reads
`vkBytes` as the bytes of `k`; and the bound of
`verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base` holds for the experiment that generates
the key from `T`, on the event that an accepted proof fails `OneShardStatementHoldsPlainBase`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c p =>
    verifyCompactSingleBytesOf_congr_key (hdec.trans hdec'.symm) c p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hshards1 hfri hadm hnum hkey
      hstmt hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
