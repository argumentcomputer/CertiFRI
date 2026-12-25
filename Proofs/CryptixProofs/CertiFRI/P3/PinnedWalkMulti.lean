import CryptixProofs.CertiFRI.P3.PinnedWalkMultiFri
import CryptixProofs.CertiFRI.P3.PinnedWalk

/-!
# The variable-arity pinned verifier under the log-strict and the ideal challenger

`pinned_walkM`: if the rounds of the byte-level log `l` carry the challenges of the field-level
oracle `f` for the grammar `pinnedGrammarM P key sys` (`ChainCoupling.CouplingFacts`), then the
variable-arity pinned batch verifier (`Stark.verifyBatchPinned true`) that accepts with the
log-strict challenger `strictLog .v6Batch l` from the initial state of the key accepts with the
ideal challenger `uChallengerTensor (spongeToFS s₀ f)`, for any Merkle hashers.

The walk is that of the binary verifier (`P3/PinnedWalk.lean`): the rounds `0` to `2` are shared
by all shards (`prefix_joint`); every shard continues from the state after `γ` with `α`, `ζ`
(`mainChallenges_joint`) and the variable-arity opening proof
(`verifyClaimsFromTensorMultiArity_joint`), along the chain `shardChainM` that the grammar parses.
The hypothesis on the key is `Admissible.pinningOk` at any list bound `L`: the walk reads only
the size bounds it gives.

`PinnedSim.WalkM` is the walk statement for the variable-arity verifier, and
`pinnedTranscriptSimulation_ofM` is `PinnedSim.pinnedTranscriptSimulation_of` for profiles that
fold with variable arity.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalkMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk

/-! ## A shard -/

section Shard

variable {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

theorem finalPoly_ne_of_checkAfterChallengesPinned {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof} {s : σ}
    {β γ acc z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (h : checkAfterChallengesPinned true iM fM C sys proof s β γ acc z0 pins = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold checkAfterChallengesPinned at h
  simp only [↓reduceIte, Bool.and_eq_true, verifyClaimsFromTensorMultiArity,
    verifyFromTensorMultiArity, verifyFromTensorWithSchedule] at h
  exact finalPoly_ne_of_shapeOkMultiArity h.1.2.2.1

/-- **A shard**: from the states related after `γ`, the check of the shard that accepts with the
log-strict challenger accepts with the ideal challenger. -/
theorem shard_jointM (hc : CouplingFacts .v6Batch l (pinnedGrammarM P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfixed : sys.FixedOk)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {pm : RawMsg} (hpm : ∀ o ∈ pm, obs3Kind o = 1) (hpmne : pm ≠ []) {β γ z0 : GoldilocksExt3}
    {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) {pins : Array (Array GoldilocksExt3)}
    (hpins : shardPinsOk sys hdr.active pins = true) (H₁ : MerkleHasher Goldilocks Digest)
    (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = pm)
    (h2 : ms0 2 = [.ext β]) {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Batch l (pinnedGrammarM P key sys) ms0 3 [.ext γ] s t)
    (h : shardOkPinned true (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys (some s)
      β γ z0 k hdr pins proof = true) :
    shardOkPinned true (prunedMmcs H₁) (prunedMmcs H₂) (idealChal s₀ f) sys t β γ z0 k hdr pins
      proof = true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  unfold shardOkPinned at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, hcheck⟩ := h
  refine ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, ?_⟩
  have hact' : hdr.active = proof.active := beq_iff_eq.mp hact
  have hlog' : hdr.logDegrees = proof.logDegrees := beq_iff_eq.mp hlog
  set acc := (claimsAccumulator β γ hdr.claims).2
  have hobs : (strictLog .v6Batch l).observe (some s) (observeNat k) =
      some (s.observe3 (observeNat k)) := rfl
  rw [hobs] at hcheck
  set s3 := s.observe3 (observeNat k)
  set t3 := (idealChal s₀ f).observe t (observeNat k)
  -- the out-of-domain point
  cases hst : (mainChallenges (strictLog .v6Batch l) (some s3) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesPinned_of_none true _ _ sys proof _ β γ acc z0 pins hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta with hζ
  set claims := openingClaimsPinned sys proof ζ z0 pins with hclaims
  set ms := shardChainM (batchFirstMessage sys pre) pm β γ k proof claims sys.fri with hms
  have hpins' : shardPinsOk sys proof.active pins = true := by rw [← hact']; exact hpins
  have hshapeC : claimShape claims = starkShapePinned sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [hclaims, claimShape_openingClaimsPinned sys proof hshape hfixed ζ z0 pins hpins', hact',
      hlog']
  have hfne : proof.openingProof.finalPoly.size ≠ 0 :=
    finalPoly_ne_of_checkAfterChallengesPinned hcheck
  have hok := roundOK_chainM hN hNp key hpre hpm hpmne (β := β) (γ := γ) hk proof hh hshapeC
    (claimValues_openingClaimsPinned_ne_nil sys proof hshape (by decide) ζ z0 pins) hfne
  have hsch := sched_chainM hN hNp key hpre (ms := ms) rfl hk rfl hh hshapeC
  -- the state after `γ` for the chain of this shard
  have hA' : RA .v6Batch l (pinnedGrammarM P key sys) ms 3 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | _ | j
    · exact h0
    · exact h1
    · exact h2
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 3 (by omega)) (hok 4 (by omega)) (hsch 3) (hsch 4) hst
  unfold checkAfterChallengesPinned at hcheck ⊢
  simp only [↓reduceIte, Bool.and_eq_true] at hcheck ⊢
  rw [hst] at hcheck
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨⟨hz, hpp⟩, htc⟩, hvc⟩, hco⟩ := hcheck
  refine ⟨⟨⟨⟨hz, hpp⟩, htc⟩, ?_⟩, hco⟩
  -- the opening proof
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hR : ∀ r, 4 + 1 + r + 1 = r + 6 := fun r => by omega
  refine verifyClaimsFromTensorMultiArity_joint s₀ f hc hf0 hs0 _ _ sys.fri claims
    proof.openingProof (j := 4) (by rw [hsch 4]; exact hS4)
    (by rw [hsch 4]; exact List.cons_ne_nil _ _) rfl
    (claimValues_openingClaimsPinned_ne_nil sys proof hshape (by decide) ζ z0 pins)
    (hsch 5) (hok 5 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC, hact', hlog']
      exact pos_tensorChallenges_starkShapePinned sys _ hact_ne proof.logDegrees)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChainM, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 6)]
    simp only [schedAtM, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 6) (by omega)
  · rw [hR]
    simp only [hms, shardChainM, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAtM, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

end Shard

/-! ## The verdict -/

section Verdict

variable {σ σ' : Type}

/-- **The verdict reads the challenger through `z₀`, `β`, `γ` and the shards.** -/
theorem verifyBatchPinnedM_of_joint (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hz : (z0Of C' init' sys pb.batch.preamble).1 = (z0Of C init sys pb.batch.preamble).1)
    (hb : (lcOf C' init' sys pb.batch.preamble pb.pinned).1 =
      (lcOf C init sys pb.batch.preamble pb.pinned).1)
    (hg : (lcOf C' init' sys pb.batch.preamble pb.pinned).2.1 =
      (lcOf C init sys pb.batch.preamble pb.pinned).2.1)
    (hsh : ∀ x ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx,
      shardOkPinned true iM fM C sys (lcOf C init sys pb.batch.preamble pb.pinned).2.2
          (lcOf C init sys pb.batch.preamble pb.pinned).1
          (lcOf C init sys pb.batch.preamble pb.pinned).2.1 (z0Of C init sys pb.batch.preamble).1
          x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2 = true →
        shardOkPinned true iM fM C' sys (lcOf C' init' sys pb.batch.preamble pb.pinned).2.2
          (lcOf C init sys pb.batch.preamble pb.pinned).1
          (lcOf C init sys pb.batch.preamble pb.pinned).2.1 (z0Of C init sys pb.batch.preamble).1
          x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2 = true)
    (h : verifyBatchPinned true iM fM C init sys pb = true) :
    verifyBatchPinned true iM fM C' init' sys pb = true := by
  have e : ∀ {τ : Type} (D : Challenger τ Goldilocks GoldilocksExt3 Digest) (i : τ),
      verifyBatchPinned true iM fM D i sys pb =
        (pb.batch.preamble.headers.size != 0
          && pb.batch.preamble.headers.size == pb.batch.proofs.size
          && pinsOk sys pb.batch.preamble pb.pinned
          && ((messagesAccumulator (lcOf D i sys pb.batch.preamble pb.pinned).1
                (lcOf D i sys pb.batch.preamble pb.pinned).2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all
              (fun x => shardOkPinned true iM fM D sys
                (lcOf D i sys pb.batch.preamble pb.pinned).2.2
                (lcOf D i sys pb.batch.preamble pb.pinned).1
                (lcOf D i sys pb.batch.preamble pb.pinned).2.1
                (z0Of D i sys pb.batch.preamble).1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator (lcOf D i sys pb.batch.preamble pb.pinned).1
                (lcOf D i sys pb.batch.preamble pb.pinned).2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)) := fun _ _ => rfl
  rw [e] at h ⊢
  rw [hz, hb, hg]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, ⟨hm, hall⟩, hsum⟩ := h
  exact ⟨hpre, ⟨hm, List.all_eq_true.mpr fun x hx => hsh x hx (List.all_eq_true.mp hall x hx)⟩,
    hsum⟩

end Verdict

/-! ## The walk -/

section Walk

theorem finalPoly_ne_of_shardOkPinnedM {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ z0 : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest} {pins : Array (Array GoldilocksExt3)}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkPinned true iM fM C sys s β γ z0 k hdr pins proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold shardOkPinned at h
  simp only [Bool.and_eq_true] at h
  exact finalPoly_ne_of_checkAfterChallengesPinned h.2.2

/-- **The walk.** The variable-arity pinned verifier that accepts with the log-strict challenger
of a log whose rounds carry the challenges of `f` accepts with the ideal challenger of `f`. -/
theorem pinned_walkM {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {L : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammarM P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks sys pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinned true (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb = true) :
    verifyBatchPinned true (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys pb = true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  obtain ⟨-, -, -, -, -, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  have hfixed := (System.admissible_sound hadm).1
  simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
  obtain ⟨hshards, hhdr, hmsgs, hmlen⟩ := Admissible.batchCoveredOk_spec hpre.1.1
  set pre := pb.batch.preamble with hpre_def
  set m0 : RawMsg := batchFirstMessage sys pre
  set pm : RawMsg := pinnedMessage pb.pinned
  -- `z₀`, `β`, `γ` on the log-strict side
  rcases hz : (strictLog .v6Batch l).sampleExt
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨z0, _ | sz⟩
  · exfalso
    have := hNA.verifyBatchPinned_of_z0_none true (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys pb
      (by rw [hz])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some sz) pm) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchPinned_of_lookup_none true (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys pb
      (by rw [hz]; exact congrArg (·.2.2) hlc)
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hz0 : z0Of (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (z0, some sz) := hz
  have hlc0 : lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned =
      (β, γ, some sγ) := by
    unfold lcOf
    rw [hz0]
    exact hlc
  -- the strict verdict, shard by shard
  have hs := hstrict
  have e : verifyBatchPinned true (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
      (some (v6BatchInit key)) sys pb =
        (pre.headers.size != 0 && pre.headers.size == pb.batch.proofs.size
          && pinsOk sys pre pb.pinned
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip pb.batch.proofs.toList).zipIdx.all
              (fun x => shardOkPinned true (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys (some sγ) β γ z0 x.2 x.1.1 (pb.pinned.getD x.2 #[])
                x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) := by
    show (pre.headers.size != 0 && pre.headers.size == pb.batch.proofs.size
          && pinsOk sys pre pb.pinned
          && ((messagesAccumulator (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre
                pb.pinned).1
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip pb.batch.proofs.toList).zipIdx.all
              (fun x => shardOkPinned true (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.2
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).1
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.1
                (z0Of (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).1
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) = _
    rw [hlc0, hz0]
  rw [e] at hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨hH, hHP⟩, hpins⟩, ⟨-, hall⟩, -⟩ := hs
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkPinned true (prunedMmcs H₁)
      (prunedMmcs H₂) (strictLog .v6Batch l) sys (some sγ) β γ z0 k pre.headers[k]
      (pb.pinned.getD k #[]) (pb.batch.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], pb.batch.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk)
      (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOk sys (pb.batch.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (pb.batch.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (pb.batch.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkPinned at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  -- the preamble is within the size bounds
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact headerOk_of hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  -- the claimed values of every shard
  simp only [pinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpins
  obtain ⟨hpsize, hpall⟩ := hpins
  have hpinsk : ∀ k (hk : k < pre.headers.size),
      shardPinsOk sys pre.headers[k].active (pb.pinned.getD k #[]) = true := by
    intro k hk
    have hk' : k < pb.pinned.size := by omega
    have := hpall (pre.headers[k], pb.pinned[k])
      (mem_zip_of (Array.getElem?_eq_getElem hk) (Array.getElem?_eq_getElem hk'))
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
    exact this
  have hpm : ∀ o ∈ pm, obs3Kind o = 1 := pinnedMessage_kinds pb.pinned
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  have hpmne : pm ≠ [] := by
    obtain ⟨hsh, ha, -⟩ := hshardFacts 0 h0
    have hp := hpinsk 0 h0
    simp only [shardPinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    obtain ⟨hpsz, hprow⟩ := hp
    have hact_ne : (activeIndices pre.headers[0].active) ≠ [] := by
      rw [ha]
      have h := hsh
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro h0'
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [h0'] at this
      exact absurd this (by decide)
    obtain ⟨ci, rest, hci⟩ := List.exists_cons_of_ne_nil hact_ne
    have hrow := hprow (ci, 0) (by rw [hci, List.zipIdx_cons]; exact List.mem_cons_self)
    have hcilt : ci < sys.circuits.size := by
      have hmem : ci ∈ activeIndices pre.headers[0].active := by rw [hci]; exact List.mem_cons_self
      simp only [activeIndices, List.mem_filter, List.mem_range] at hmem
      have := hsh
      simp only [Stark.shapeOk, Bool.and_eq_true, beq_iff_eq] at this
      rw [ha] at hmem
      omega
    have hw : 0 < pinnedWidth sys ci := by
      unfold pinnedWidth
      have := Admissible.mainWidthOk_spec hmainOk (sys.circuits[ci]'hcilt)
        (Array.getElem_mem hcilt)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hcilt, Option.getD_some]
      omega
    have hk' : 0 < pb.pinned.size := by omega
    have hpos : 0 < (pb.pinned.getD 0 #[]).size := by rw [hpsz, hci]; simp
    have hrowpos : 0 < ((pb.pinned.getD 0 #[]).getD 0 #[]).size := by
      simp only at hrow
      rw [hrow]; exact hw
    refine pinnedMessage_ne_nil (shard := pb.pinned.getD 0 #[]) ?_
      (row := (pb.pinned.getD 0 #[]).getD 0 #[]) ?_ (v := ((pb.pinned.getD 0 #[]).getD 0 #[])[0])
      (Array.getElem_mem hrowpos)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
      exact Array.getElem_mem hk'
    · have hsh0 : pb.pinned.getD 0 #[] = pb.pinned[0] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
      generalize pb.pinned.getD 0 #[] = sh at hsh0 hpos ⊢
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos, Option.getD_some]
      exact Array.getElem_mem hpos
  -- the shared rounds, read along the chain of shard `0`
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  have hpins0 : shardPinsOk sys (pb.batch.proofs[0]'(by omega)).active
      (pb.pinned.getD 0 #[]) = true := by rw [← ha0]; exact hpinsk 0 h0
  set proof0 := pb.batch.proofs[0]'(by omega)
  set claims0 := openingClaimsPinned sys proof0 0 z0 (pb.pinned.getD 0 #[])
  have hshape0 : claimShape claims0 = starkShapePinned sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [claimShape_openingClaimsPinned sys proof0 hsh0 hfixed 0 z0 _ hpins0, ha0, hl0]
  have hok0 := roundOK_chainM hN hNp key hPre hpm hpmne (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    (claimValues_openingClaimsPinned_ne_nil sys proof0 hsh0 (by decide) 0 z0 _)
    (finalPoly_ne_of_shardOkPinnedM (hshard 0 h0))
  have hsch0 := sched_chainM hN hNp key hPre
    (ms := shardChainM m0 pm β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hz
  obtain ⟨hzI, hβI, hγI, hA⟩ := prefix_joint (G := pinnedGrammarM P key sys)
    (ms := shardChainM m0 pm β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hok0 2 (by omega)) (hsch0 0) (hsch0 1) (hsch0 2)
    hpmne hz hlc rfl
  -- the verdict
  rw [← hinit] at hz
  have hzI' : (z0Of (idealChal s₀ f) UStateTensor.init sys pre).1 = z0 := hzI
  have hβI' : (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).1 = β := hβI
  have hγI' : (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).2.1 = γ := hγI
  have hA' : RA .v6Batch l (pinnedGrammarM P key sys)
      (shardChainM m0 pm β γ 0 proof0 claims0 sys.fri) 3 [.ext γ] sγ
      (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).2.2 := hA
  refine verifyBatchPinnedM_of_joint (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
    (idealChal s₀ f) (some (v6BatchInit key)) UStateTensor.init sys pb
    (by rw [hz0, hzI']) (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro x hx hsx
  rw [hlc0, hz0] at hsx ⊢
  obtain ⟨hxh, hxp⟩ := mem_zip_zipIdx hx
  have hk : x.2 < pre.headers.size := (Array.getElem?_eq_some_iff.mp hxh).1
  have hx1 : pre.headers[x.2] = x.1.1 := (Array.getElem?_eq_some_iff.mp hxh).2
  have hpinsx := hpinsk x.2 hk
  rw [hx1] at hpinsx
  exact shard_jointM hc hN hNp hfixed hfslots hslots hPre hpm hpmne
    ((Nat.le_of_lt hk).trans (hshards.trans hN.shards)) hxh hpinsx H₁ H₂ x.1.2 rfl rfl rfl hA' hsx

end Walk

/-! ## The simulation statement -/

section Sim

open ByteLinkPinned Cryptix.CertiFRI.P3.Wire

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The walk statement for the grammar `G` and the variable-arity pinned verifier.** -/
def WalkM (P : Profile) (key : Key) (sys : System Goldilocks Digest) (G : Grammar) (s₀ : Digest)
    (fslots slots : ℕ) : Prop :=
  ∀ (l : Log ByteAns) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x),
    CouplingFacts .v6Batch l G s₀ f → ∀ pb : PinnedBatch,
      P.pinnedPreambleChecks sys pb.batch = true →
      ∀ (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest),
        verifyBatchPinned true (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
          (some (v6BatchInit key)) sys pb = true →
        verifyBatchPinned true (prunedMmcs H₁) (prunedMmcs H₂)
          (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
          UStateTensor.init sys pb = true

omit [NeZero fslots] [NeZero slots] in
/-- `pinned_walkM` as the walk statement. -/
theorem pinnedWalkM_walk {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {L : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) : WalkM P key sys (pinnedGrammarM P key sys) s₀ fslots slots :=
  fun _ _ hc pb hpre H₁ H₂ hstrict =>
    pinned_walkM hadm hpinOk hmainOk hfslots hslots s₀ hc pb hpre H₁ H₂ hstrict

/-- **`PinnedTranscriptSimulation` from the coupling and the walk**, for profiles that fold with
variable arity. -/
theorem pinnedTranscriptSimulation_ofM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = true) {G : Grammar} {s₀ : Digest}
    (hcoup : PinnedSim.Coupling G s₀ fslots slots) (hwalk : WalkM P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulation P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (G.maxDigests + 10) := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithful P key sys
  refine ⟨verifyM, StrictAccepts P key sys, prefixDigest G.initBytes, hv, hfaith,
    ⟨simulator DigestWords.digestWords .v6Batch G s₀ (prefixDigest G.initBytes) _ _ ?_⟩⟩
  intro l st l' L pb hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  unfold batchPinnedPrunedSpongeAccepts
  rw [hma]
  exact hwalk l f (hcoup l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

/-- **The transcript simulator of the pinned byte-level check**, for profiles that fold with
variable arity and keys passing the admissibility checks. -/
theorem pinnedTranscriptSimulationM {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {L : ℕ} (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulation P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) := by
  obtain ⟨h₁, h₂, h₃⟩ := pinnedGrammarM_props P key sys
  have h := pinnedTranscriptSimulation_ofM hma (PinnedSim.coupling_of (s₀ := s₀) h₁ h₂ h₃)
    (pinnedWalkM_walk hadm hpinOk hmainOk hfslots hslots s₀)
  rwa [pinnedGrammarM_maxDigests] at h

end Sim

end Cryptix.CertiFRI.P3.PinnedWalkMulti
