import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardMulti
import CryptixProofs.CertiFRI.Exec.Stark.OneShardField

/-!
# Straight-line extraction for the one-shard verifier with lookup balance in the field

The one-shard statement with lookup balance in the field, `OneShardStatementHoldsField`
(`Exec/Stark/OneShardField.lean`), asks for a family satisfying `FieldWitness` at the bounds of
one shard: degrees, fixed columns, constraints, the sender bound for unit batch messages, and
lookup balance in the field. It needs no check on the key (`oneShardBalanceKeyOk`) and none on the
claims and messages. This file states that the extractions of `Exec/Stark/ExtractOneShard.lean`
and `Exec/Stark/ExtractOneShardMulti.lean` satisfy it.

## Main results

* `fieldWitness_of_oneShardFieldWitness`: a field witness of a preamble of one shard within the
  bounds satisfies `FieldWitness` at the bounds of one shard.
* `knowledge_tensorFixed_fieldWitness_unique_sq`, `knowledge_tensorFixedMulti_fieldWitness_unique_sq`:
  the probability that the verifier accepts an attempt within the bounds while the extracted
  family does not satisfy `FieldWitness` (the body of `OneShardStatementHoldsField`), or its
  stage-1 tuple is not determined by the openings, is at most the bound of
  `knowledge_tensorFixed_field_unique_sq` (resp. its variable-arity counterpart), with no key
  check.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

section Witness

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **A field witness of a preamble of one shard is a witness of its field statement**: within
the bounds `B`, the sender bound at the bounds of one shard follows from the constraints. -/
theorem fieldWitness_of_oneShardFieldWitness {B : BatchBounds} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} (hpre : PreOk sys B.toBounds pre) (hhdr : pre.headers = #[hdr])
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hw : OneShardFieldWitness M sys T pre w) :
    FieldWitness M sys T (oneShardBounds sys B) pre w := by
  obtain ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩, hbal⟩ := hw
  exact ⟨hdeg, hfix, ⟨β, γ, acc0, accs, hfail⟩,
    senderBound_of_not_circCFail (preOk_oneShardBounds hpre hhdr)
      (rowBudgetOk_oneShardBounds hpre hhdr) hfail, hbal⟩

end Witness

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

/-- **The extraction is valid for the field statement of one shard**: the extracted family
satisfies `FieldWitness` at the bounds of one shard (the body of `OneShardStatementHoldsField`),
and the extracted stage-1 tuple is determined by the log and the openings. -/
def ExtractedOneShardFieldWitnessValid (B : BatchBounds)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  FieldWitness M sys T (oneShardBounds sys B) a.2.preamble (extractOneShard s₀ M sys T θ l a) ∧
    ExtractedStageOneUnique s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, for the
field statement of one shard, with the stage-1 tuple determined by the openings.** The
hypotheses of `knowledge_tensorFixed_field_unique_sq`, with no key check: the probability that
the verifier accepts an attempt `(d, a)` within the bounds while the extraction is not valid
(`ExtractedOneShardFieldWitnessValid`) is at most the bound of
`knowledge_tensorFixed_field_unique_sq`. -/
theorem knowledge_tensorFixed_fieldWitness_unique_sq [Fintype K] [Fintype D] [Nonempty D]
    (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldWitnessValid s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono (fun out l ⟨hex, hcov, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixed_field_unique_sq s₀ M sys T θ B.toBounds hplain h2 hfixed hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ :=
    oneShard_of_batchTensorPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  have hpre : PreOk sys B.toBounds (attempt out.1).2.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  exact fieldWitness_of_oneShardFieldWitness hpre hhdr1 hv.1

end Main

section MainMulti

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)

/-- **The variable-arity extraction is valid for the field statement of one shard.** -/
def ExtractedOneShardFieldWitnessValidMulti (B : BatchBounds)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  FieldWitness M sys T (oneShardBounds sys B) a.2.preamble (extractOneShardMulti s₀ M sys T θ l a) ∧
    ExtractedStageOneUniqueMulti s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard variable-arity verifier for a key generated from fixed
traces, for the field statement of one shard, with the stage-1 tuple determined by the
openings.** The hypotheses of `knowledge_tensorFixedMulti_field_unique_sq`, with no key check. -/
theorem knowledge_tensorFixedMulti_fieldWitness_unique_sq [Fintype K] [Fintype D] [Nonempty D]
    (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldWitnessValidMulti s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono (fun out l ⟨hex, hcov, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixedMulti_field_unique_sq s₀ M sys T hcap θ B.toBounds hplain h2 hfixed
      hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedMultiAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  have hpre : PreOk sys B.toBounds (attempt out.1).2.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  exact fieldWitness_of_oneShardFieldWitness hpre hhdr1 hv.1

end MainMulti

end Cryptix.CertiFRI.Exec.Stark
