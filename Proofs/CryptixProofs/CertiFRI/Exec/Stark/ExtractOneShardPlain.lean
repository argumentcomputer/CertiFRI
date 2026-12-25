import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardField

/-!
# Straight-line extraction for the plain statement of one shard

For a key whose zeros are plain (`Admissible.constraintsPlainOk`: no zero reads the lookup trace,
public values or challenges), the field witness of the extraction gives the plain field statement
(`FieldWitnessPlain`, the body of `OneShardStatementHoldsFieldPlain`): the stage-1 projections of
the extracted tuples have the fixed traces as their fixed columns on every row, and every zero of
every active circuit vanishes on every row of the extracted fixed and main columns
(`FieldWitness.plain`). The heights of the active circuits are those of their fixed traces by the
shape check of the accepted proof (`oneShard_heights`).

## Main results

* `oneShard_heights`: for a preamble of one shard, the height condition of `FieldWitness.plain`.
* `knowledge_tensorFixed_fieldPlain_unique_sq`, `knowledge_tensorFixedMulti_fieldPlain_unique_sq`:
  the probability that the verifier accepts while the extraction does not satisfy the plain field
  statement of one shard, or its stage-1 tuple is not determined by the openings, is at most the
  bound of `knowledge_tensorFixed_fieldWitness_unique_sq` (resp. its variable-arity counterpart).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

section Heights

variable {sys : System F D}

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- **The heights of the active circuits of a preamble of one shard** are those of their fixed
traces, when the proof of the shard passes the shape check and agrees with the header. -/
theorem oneShard_heights {InputProof CommitProof : Type} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} (hhdr : pre.headers = #[hdr])
    {proof : Proof F EF D InputProof CommitProof} (hshape : Stark.shapeOk sys proof = true)
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees) :
    ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
  exact heights_of_shapeOk hshape hactive hlogs _ (getElem_mem_zipIdx _ i)

end Heights

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

/-- **The extraction is valid for the plain field statement of one shard**: the stage-1
projections of the extracted family satisfy `FieldWitnessPlain` at the bounds of one shard (the
body of `OneShardStatementHoldsFieldPlain`), and the extracted stage-1 tuple is determined by the
log and the openings. -/
def ExtractedOneShardFieldPlainValid (B : BatchBounds)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  FieldWitnessPlain M sys T (oneShardBounds sys B) a.2.preamble
      (fun h p => projTuple1 _ (extractOneShard s₀ M sys T θ l a h p)) ∧
    ExtractedStageOneUnique s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, for
the plain field statement of one shard.** The hypotheses of
`knowledge_tensorFixed_fieldWitness_unique_sq` and the key check that every zero is plain. -/
theorem knowledge_tensorFixed_fieldPlain_unique_sq [Fintype K] [Fintype D] [Nonempty D]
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
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldPlainValid s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono (fun out l ⟨hex, hcov, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixed_fieldWitness_unique_sq s₀ M sys T θ B hplain h2 hfixed hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, proof, -, -, hhdr1, -, hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  exact hv.1.plain hplainC hT fun q hq =>
    oneShard_heights (sys := sys.withFixedCommit (attempt out.1).1) hhdr1 hshape hactive hlogs q hq

end Main

section MainMulti

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)

/-- **The variable-arity extraction is valid for the plain field statement of one shard.** -/
def ExtractedOneShardFieldPlainValidMulti (B : BatchBounds)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  FieldWitnessPlain M sys T (oneShardBounds sys B) a.2.preamble
      (fun h p => projTuple1 _ (extractOneShardMulti s₀ M sys T θ l a h p)) ∧
    ExtractedStageOneUniqueMulti s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard variable-arity verifier for a key generated from fixed
traces, for the plain field statement of one shard.** -/
theorem knowledge_tensorFixedMulti_fieldPlain_unique_sq [Fintype K] [Fintype D] [Nonempty D]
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
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldPlainValidMulti s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono (fun out l ⟨hex, hcov, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixedMulti_fieldWitness_unique_sq s₀ M sys T hcap θ B hplain h2 hfixed
      hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedMultiAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, proof, -, -, hhdr1, -, hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  exact hv.1.plain hplainC hT fun q hq =>
    oneShard_heights (sys := sys.withFixedCommit (attempt out.1).1) hhdr1 hshape hactive hlogs q hq

end MainMulti

end Cryptix.CertiFRI.Exec.Stark
