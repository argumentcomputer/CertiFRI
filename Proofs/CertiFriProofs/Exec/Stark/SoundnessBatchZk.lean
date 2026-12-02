import CertiFriProofs.Exec.Stark.SoundnessTensorSpongeZk

/-!
# Ideal-model soundness of the hiding batch verifier

Hiding counterpart of `verifyBatchTensorMultiArityPrunedSpongeJ_good` and
`soundness_verifyBatchTensorMultiArityPrunedSpongeJ` (`Exec/Stark/SoundnessTensorSponge.lean`):
the multi-arity hiding batch verifier `Stark.verifyBatchTensorMultiArityZk` with salted pruned
openings (`hidingMmcs (prunedMmcs …)` over the ideal salted hashers of
`Exec/Stark/HidingSponge.lean`) against an incremental sponge, any number of shards, constraints
only.

The unpruning of an accepted hiding check, `UnpruneZk`, is the step of the opening-protocol run
lemma of the hiding verifier (`Exec/Stark/HidingRun.lean`) that the theorems take as a
hypothesis: an accepted check of a proof with salted pruned openings restores explicit salted
paths on the hash queries of the oracle, and the run facts (`RunFactsZk`) hold for the restored
proof.

## Main definitions

* `batchLookupZk`: the lookup challenges of a hiding batch.
* `BatchCoveredZk`: the preamble of a hiding batch is within the bounds.
* `BatchViolatesTensorPrunedSpongeJZk`: some active circuit of some shard has no tuple of its
  Johnson ball satisfying its constraints, read through `unsaltCom (spongeCommittedRow l)`.
* `UnpruneZk`: the unpruning of accepted hiding checks against an oracle.

## Main results

* `shardOkTensorMultiArityZk_of_batchAcceptsZk`: what the hiding batch verifier checks of each
  shard.
* `verifyBatchTensorMultiArityPrunedSpongeJZk_good`: deterministic soundness of an accepted hiding
  batch in a good log, for any plug point.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJZk`: **for a system with one circuit, the
  probability that the hiding batch verifier accepts a covered batch in which some active circuit
  of some shard has no tuple of its Johnson ball satisfying its constraints is at most
  `N * εmax + 3 N ^ 2 / (2 |D|)`**, with `N = Q + B.shards * shardQueriesPrunedSponge`.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.Sponge (HashOnlyAnswer mapHashToSponge)

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

section BatchZk

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) (ι : S → K)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- The lookup challenges of a hiding batch with the preamble `pre` against the oracle `f`. -/
noncomputable def batchLookupZk (f : ∀ x, STAns F EF D K fslots slots width x)
    (pre : BatchPreamble F D) : EF × EF :=
  ((lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys pre))).1,
    (lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys pre))).2.1)

/-- The preamble of a hiding batch is within the bounds `B`. -/
structure BatchCoveredZk (a : BAttemptPrunedZk F EF D S) : Prop where
  shards : a.preamble.headers.size ≤ B.shards
  claims : ∀ h ∈ a.preamble.headers, h.claims.size ≤ B.claims ∧ ∀ c ∈ h.claims, c.size ≤ B.len
  messages : a.preamble.messages.size ≤ B.messages
  message_len : ∀ m ∈ a.preamble.messages, m.args.size ≤ B.len

/-- **The hiding batch violates its constraints**: some shard has an active circuit failing some
constraint for every tuple of its Johnson ball, read through `unsaltCom (spongeCommittedRow l)`,
at the lookup challenges of the batch. -/
def BatchViolatesTensorPrunedSpongeJZk (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) :
    Prop :=
  ∃ (i : ℕ) (hdr : ShardHeader F D)
    (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))),
    a.preamble.headers[i]? = some hdr ∧ a.proofs[i]? = some proof ∧
    ConstraintFailJZk M sys prm θ (M.baseRows (unsaltCom (spongeCommittedRow l))) proof.active
      proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
      (M.ext.toModel (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1)
      (M.ext.toModel (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2)
      (M.ext.toModel (claimsAccumulator (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
        (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2 hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel)

/-- **The unpruning of accepted hiding checks against the oracle `f`**: a proof with salted
pruned openings that passes `shapeOkZk` and whose check after the lookup challenges passes, on
the hiding chain of a shard at a challenger state reached by that chain, has the unpruning facts
`UnpruneFactsZk`. -/
def UnpruneZk (f : ∀ x, STAnsSponge F EF D K fslots slots width x) : Prop :=
  ∀ (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (m0 mid : RawMsg F EF D) (β γ acc : EF)
    (s : UStateTensor F EF D),
    (∀ o ∈ mid, ∃ a : F, o = .base a) →
    shapeOkZk prm sys pproof = true →
    γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
        1).field →
    UAtTensor (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0 →
    checkAfterChallengesTensorMultiArityZk
      (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf (spongeToFS s₀ f)))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true →
    UnpruneFactsZk s₀ M sys prm ι hcap f pproof m0 mid β γ acc

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **What the hiding batch verifier checks of each shard**: the shape check, the header, and
the check after the lookup challenges, at the state of the batch transcript after the position
of the shard. -/
theorem shardOkTensorMultiArityZk_of_batchAcceptsZk
    {f : ∀ x, STAns F EF D K fslots slots width x} {a : BAttemptPrunedZk F EF D S}
    (hacc : batchTensorMultiArityPrunedAcceptsZk M sys prm ι f a = true) :
    a.preamble.headers.size = a.proofs.size ∧
      ∀ (i : ℕ) (hdr : ShardHeader F D)
        (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
          (HidingMultiProof S (PrunedPaths D))),
        a.preamble.headers[i]? = some hdr → a.proofs[i]? = some proof →
        shapeOkZk prm sys proof = true ∧ hdr.active = proof.active ∧
          hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
          checkAfterChallengesTensorMultiArityZk
            (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf f))))
            (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf f))))
            (uChallengerTensor f M.toFieldModel) sys proof
            ((uChallengerTensor f M.toFieldModel).observe
              (lookupChallenges (uChallengerTensor f M.toFieldModel)
                ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
                  (batchFirstMessage sys a.preamble))).2.2 (observeNat i))
            (batchLookupZk M sys f a.preamble).1 (batchLookupZk M sys f a.preamble).2
            (claimsAccumulator (batchLookupZk M sys f a.preamble).1
              (batchLookupZk M sys f a.preamble).2 hdr.claims).2 = true := by
  simp only [batchTensorMultiArityPrunedAcceptsZk, Stark.verifyBatchTensorMultiArityZk,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hacc
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := hacc
  refine ⟨hsz, fun i hdr proof hhdr hproof => ?_⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensorMultiArityZk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, -, hcheck⟩ := h
  exact ⟨hshape, hactive, hstage1, hlogs, hcheck⟩

omit [TwoAdicOps F] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- A hiding proof that passes `shapeOkZk`, with a header that agrees with it and claims within
the bounds, has a header within the bounds. -/
theorem headerOk_of_shapeOkZk {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (hshape : shapeOkZk prm sys proof = true)
    {hdr : ShardHeader F D} (hactive : hdr.active = proof.active)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hclaims : hdr.claims.size ≤ B.claims) (hlen : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr := by
  have hf := shapeZkFacts_of_shapeOkZk hshape
  refine ⟨by rw [hactive]; exact hf.active_size, by rw [hlogs, hactive]; exact hf.logDegrees_size,
    fun pos => ?_, hclaims, hlen⟩
  rw [hlogs]
  by_cases hpos : pos < (activeIndices proof.active).length
  · have hmem : ((activeIndices proof.active)[pos], pos) ∈ (activeIndices proof.active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hpos
    exact (active_of_shapeOkZk hshape hmem).2.1
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [hf.logDegrees_size]; omega),
      Option.getD_none]
    exact Nat.zero_le _

/-- **Deterministic soundness of an accepted hiding batch in a good log**, for any number of
shards and any plug point: every shard of the batch, with the commitments, accumulators and
lookup challenges of the batch, does not fail (for some values of the challenges `α, ζ` of the
shard), read through `unsaltCom (spongeCommittedRow l)`; the trace domains of the shard exist in
the field, and its logical transcript is in the state `P` of the good log. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJZk_good {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    {Q : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {Fail : ShardView F EF D K → Compiled.Committed K D → Prop}
    (hgoodQ : GoodOfDoomedZk M sys prm hcap (batchVariant sys B N) B Q Fail)
    (hFail : FailCongrZk sys Fail) (hheightOk : sys.HeightOk)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → Q (unsaltMsgs msgs) chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (hunp : UnpruneZk s₀ M sys prm ι hcap f)
    (a : BAttemptPrunedZk F EF D S) {l₀ : Log (STAnsSponge F EF D K fslots slots width)}
    {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a = true)
    (hcov : BatchCoveredZk B a)
    {i : ℕ} {hdr : ShardHeader F D}
    {proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))}
    (hhdr : a.preamble.headers[i]? = some hdr) (hproof : a.proofs[i]? = some proof) :
    (∃ α ζ : K, ¬ Fail ⟨hdr, proof.stage2Commit, proof.quotientCommit,
        (claimsAccumulator (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
          (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2 hdr.claims).2,
        proof.intermediateAccumulators,
        M.ext.toModel (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1,
        M.ext.toModel (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2, α, ζ⟩
      (M.baseRows (unsaltCom (spongeCommittedRow l)))) ∧
      logMaxHeight sys.fri.logBlowup
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P (batchFirstMessage sys a.preamble) l
        (M.ext.toModel (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1)
        (M.ext.toModel (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2) := by
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArityZk_of_batchAcceptsZk M sys prm ι (f := spongeToFS s₀ f) hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shapeOkZk sys prm B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[i]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B _ _ 0 hout i hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensorMultiZk M sys prm proof
        (batchFirstMessage sys a.preamble) [observeNat i] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMultiZk M sys prm proof
            (batchFirstMessage sys a.preamble) [observeNat i]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensorMultiZk M sys prm proof
      (batchFirstMessage sys a.preamble) [observeNat i] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMultiZk M sys prm proof
          (batchFirstMessage sys a.preamble) [observeNat i]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat i)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensorMultiZk M sys prm proof
        (batchFirstMessage sys a.preamble) [observeNat i] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMultiZk M sys prm proof
            (batchFirstMessage sys a.preamble) [observeNat i]) 2)) = i :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  have hmid : ∀ o ∈ [observeNat (F := F) (EF := EF) (D := D) i], ∃ a : F, o = .base a :=
    fun o ho => ⟨_, List.mem_singleton.mp ho⟩
  have hup := hunp proof (batchFirstMessage sys a.preamble) [observeNat i] _ _ _ _ hmid hshape
    hγ hs' hcheck
  obtain ⟨hres, htwo, ht⟩ := shard_goodTensorMultiPrunedSpongeJZk s₀ M sys prm ι hcap
    (batchVariant sys B N) B hgoodQ hFail hheightOk hP hnil hgood hf proof
    (batchFirstMessage sys a.preamble) [observeNat i] hm0 hmid hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ hβ hγ rfl hup
  exact ⟨⟨_, _, hres⟩, htwo, ht⟩

/-- **Ideal-model soundness of the hiding batch verifier, constraints**, for a system with one
circuit, any number of shards, beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`), under any
bound `εpcs` on the round errors of the opening protocol at the hiding shapes: an adversary
making `Q` oracle queries produces, with probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`
(`N = Q + B.shards * shardQueriesPrunedSponge sys B twoAdicity`), a covered hiding batch that the
verifier accepts and in which some active circuit of some shard has no tuple of its Johnson ball
satisfying its constraints. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJZk [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hone : sys.circuits.size ≤ 1) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJZk s₀ M sys prm θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJZkU_le M sys prm hcap s₀ (batchVariant sys B N) θ B
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots
      hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv
        attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArityZk_of_batchAcceptsZk M sys prm ι (f := spongeToFS s₀ f) hacc
  obtain ⟨-, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
  obtain ⟨⟨α, ζ, hno⟩, -, -⟩ := verifyBatchTensorMultiArityPrunedSpongeJZk_good s₀ M sys prm ι
    hcap B hN hcast (goodOfDoomedZk_sdoomedTensorMultiJLZk hfixed hone hθρ hθ1)
    failCongrZk_cFailJZk hheightOk (fun _ _ h => h)
    (sdoomedTensorMultiJLZkU_nil M sys prm hcap _ θ B) hgood hf (hunp f) (attempt a) hcomp
    hacc hcov hhdr hproof
  refine hno ?_
  show ConstraintFailJZk M sys prm θ _ hdr.active hdr.logDegrees hdr.stage1Commit _ _ _ _ _ _
  rw [hactive, hstage1, hlogs]
  exact hfail

end BatchZk

end CertiFri.Exec.Stark
