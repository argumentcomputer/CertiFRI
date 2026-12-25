import CryptixProofs.CertiFRI.P3.UnpinnedWalkZk

/-!
# The walk of the hiding batch verifier and its transcript simulator

* `shardZ_joint`: from the states related after `γ`, the check of a hiding shard that accepts
  with the log-strict challenger accepts with the ideal challenger, for any commitment schemes.
* `zk_walk`: **the hiding batch verifier that accepts with the log-strict challenger of a log
  whose rounds carry the challenges of `f` (`ChainCoupling.CouplingFacts` for `zkGrammar`)
  accepts with the ideal challenger of `f`**, on every batch within the size bounds of the
  profile.
* `batchTranscriptSimulationZk`: the transcript simulator of the hiding byte-level batch check
  of a variable-arity profile, for the ideal hiding verifier with the salt embedding
  `TranscriptSimZk.saltEmbed`: at most `S + 11` coordinate queries, at most `5` of them
  coordinates of squeeze queries, per byte-level query.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalkZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open ByteTranscript PinnedWalk PinnedWalkMulti UnpinnedWalk Cryptix.CertiFRI.P3.Wire

/-! ## Fail-closed -/

section FailClosed

variable {σ : Type} {C : Challenger (Option σ) Goldilocks GoldilocksExt3 Digest}
  (hC : NoneAbsorbing C)
include hC

theorem checkAfterChallengesTensorMultiArityZk_of_none (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (sys : System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (s : Option σ) (beta gamma acc : GoldilocksExt3)
    (hfail : (mainChallenges C s proof).state = none) :
    checkAfterChallengesTensorMultiArityZk iM fM C sys proof s beta gamma acc = false := by
  unfold checkAfterChallengesTensorMultiArityZk
  dsimp only
  rw [hfail]
  simp [verifyClaimsFromTensorMultiArity, hC.verifyFromTensorMultiArity_none]

/-- A `none` after the lookup challenges makes the hiding batch verifier reject. -/
theorem verifyBatchTensorMultiArityZk_of_lookup_none (hp : HidingParams)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ)
    (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll init (batchFirstMessage sys b.preamble))).2.2 =
      none) :
    verifyBatchTensorMultiArityZk hp iM fM C init sys b = false := by
  have hshard : ∀ (beta gamma : GoldilocksExt3) (shard : ℕ)
      (header : ShardHeader Goldilocks Digest)
      (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof),
      shardOkTensorMultiArityZk hp iM fM C sys none beta gamma shard header proof = false := by
    intro beta gamma shard header proof
    unfold shardOkTensorMultiArityZk
    dsimp only
    rw [hC.observe_none, checkAfterChallengesTensorMultiArityZk_of_none hC iM fM sys proof _ _ _ _
      (hC.mainChallenges_none proof)]
    simp
  unfold verifyBatchTensorMultiArityZk
  dsimp only
  rw [hfail]
  simp only [hshard]
  cases hh : b.preamble.headers.size with
  | zero => simp
  | succ n =>
    cases hp' : b.proofs.size with
    | zero => simp
    | succ k =>
      have hl : (b.preamble.headers.toList.zip b.proofs.toList).zipIdx ≠ [] := by
        rw [Ne, ← List.length_eq_zero_iff, List.length_zipIdx, List.length_zip,
          Array.length_toList, Array.length_toList, hh, hp']
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl
      rw [hx]
      simp

end FailClosed

theorem v6ZkBatchInit_eq_absorbing (key : ZkKey) :
    v6ZkBatchInit key = absorbing (v6ZkBatchInit key).input := by
  have hx := v6ZkBatchInit_exhausted key
  have ho : (v6ZkBatchInit key).output = [] := by
    show ([observeNat 3, observeNat 2, .digest key.key.vkDigest].foldl ChallengerState.observe3
      (ChallengerState.new (v6ZkSeed key))).output = []
    simp only [List.foldl_cons, List.foldl_nil, observe3_eq, ChallengerState.observeBytes]
  generalize v6ZkBatchInit key = x at hx ho ⊢
  obtain ⟨i, o, ex⟩ := x
  simp only at hx ho
  subst hx ho
  rfl

/-! ## A shard -/

section Shard

variable {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

theorem finalPoly_ne_of_shardOkTensorMultiArityZk {σ : Type} {hp : HidingParams}
    {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkTensorMultiArityZk hp iM fM C sys s β γ k hdr proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold shardOkTensorMultiArityZk checkAfterChallengesTensorMultiArityZk at h
  simp only [Bool.and_eq_true, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at h
  exact finalPoly_ne_of_shapeOkMultiArity h.2.2.1.2.2.1

/-- **A hiding shard**: from the states related after `γ`, the check of the shard that accepts
with the log-strict challenger accepts with the ideal challenger. -/
theorem shardZ_joint (hc : CouplingFacts .v6ZkBatch l (zkGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6ZkBatch l (zkGrammar P key sys) ms0 2 [.ext γ] s t)
    (h : shardOkTensorMultiArityZk key.hidingParams iM fM (strictLog .v6ZkBatch l) sys
      (some s) β γ k hdr proof = true) :
    shardOkTensorMultiArityZk key.hidingParams iM fM (idealChal s₀ f) sys t β γ k hdr
      proof = true := by
  have hNA := noneAbsorbing_strictLog .v6ZkBatch l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  have hfne := finalPoly_ne_of_shardOkTensorMultiArityZk h
  unfold shardOkTensorMultiArityZk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, hcheck⟩ := h
  refine ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, ?_⟩
  have hact' : hdr.active = proof.active := beq_iff_eq.mp hact
  have hlog' : hdr.logDegrees = proof.logDegrees := beq_iff_eq.mp hlog
  set acc := (claimsAccumulator β γ hdr.claims).2
  have hobs : (strictLog .v6ZkBatch l).observe (some s) (observeNat k) =
      some (s.observe3 (observeNat k)) := rfl
  rw [hobs] at hcheck
  set s3 := s.observe3 (observeNat k)
  cases hst : (mainChallenges (strictLog .v6ZkBatch l) (some s3) proof).state with
  | none =>
    rw [checkAfterChallengesTensorMultiArityZk_of_none hNA _ _ sys proof _ β γ acc hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6ZkBatch l) (some s3) proof).zeta with hζ
  set claims := openingClaimsZk sys proof ζ with hclaims
  set ms := shardChainZ (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hshapeC : claimShape claims = hidingShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) key.hidingParams hdr.active
        hdr.logDegrees := by
    rw [hclaims, claimShape_openingClaimsZk key.hidingParams sys proof hshape ζ, hact', hlog']
  have hok := roundOKZ_chain key hN hNp hpre (β := β) (γ := γ) hk proof hh hshapeC
    (claimValues_openingClaimsZk_ne_nil key.hidingParams sys proof hshape ζ) hfne
  have hsch := schedZ_chain key hN hNp hpre (ms := ms) rfl hk rfl hh hshapeC
  have hA' : RA .v6ZkBatch l (zkGrammar P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  unfold checkAfterChallengesTensorMultiArityZk at hcheck ⊢
  simp only [Bool.and_eq_true] at hcheck ⊢
  rw [hst] at hcheck
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨hz, htc⟩, hvc⟩, hco⟩ := hcheck
  refine ⟨⟨⟨hz, htc⟩, ?_⟩, hco⟩
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hW := (shapeZkFacts_of_shapeOkZk hshape).randomizerWidth
  have hR : ∀ r, 3 + 1 + r + 1 = r + 5 := fun r => by omega
  refine verifyClaimsFromTensorMultiArity_joint s₀ f hc hf0 hs0 _ _ sys.fri claims
    proof.openingProof (j := 3) (by rw [hsch 3]; exact hS4)
    (by rw [hsch 3]; exact List.cons_ne_nil _ _)
    rfl (claimValues_openingClaimsZk_ne_nil key.hidingParams sys proof hshape ζ)
    (hsch 4) (hok 4 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC]
      exact pos_tensorChallenges_hidingShape sys _ _ hW _ _)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChainZ, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 5)]
    simp only [schedAtZ, schedAtM, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 5) (by omega)
  · rw [hR]
    simp only [hms, shardChainZ, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAtZ, schedAtM, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

end Shard

/-! ## The verdict -/

section Verdict

variable {σ σ' : Type}

/-- **The verdict of the hiding verifier reads the challenger through `β`, `γ` and the
shards.** -/
theorem verifyBatchTensorMultiArityZk_of_joint (hp : HidingParams) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfU C' init' sys b.preamble).1 = (lcOfU C init sys b.preamble).1)
    (hg : (lcOfU C' init' sys b.preamble).2.1 = (lcOfU C init sys b.preamble).2.1)
    (hsh : ∀ x ∈ (b.preamble.headers.toList.zip b.proofs.toList).zipIdx,
      shardOkTensorMultiArityZk hp iM fM C sys (lcOfU C init sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true →
        shardOkTensorMultiArityZk hp iM fM C' sys (lcOfU C' init' sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true)
    (h : verifyBatchTensorMultiArityZk hp iM fM C init sys b = true) :
    verifyBatchTensorMultiArityZk hp iM fM C' init' sys b = true := by
  have e : ∀ {τ : Type} (D : Challenger τ Goldilocks GoldilocksExt3 Digest) (i : τ),
      verifyBatchTensorMultiArityZk hp iM fM D i sys b =
        ((b.preamble.headers.size != 0 && b.preamble.headers.size == b.proofs.size)
          && ((messagesAccumulator (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1
                (b.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (b.preamble.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityZk hp iM fM D sys (lcOfU D i sys b.preamble).2.2
                (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1 x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1
                (b.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)) := fun _ _ => rfl
  rw [e] at h ⊢
  rw [hb, hg]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, ⟨hm, hall⟩, hsum⟩ := h
  exact ⟨hpre, ⟨hm, List.all_eq_true.mpr fun x hx => hsh x hx (List.all_eq_true.mp hall x hx)⟩,
    hsum⟩

end Verdict

/-! ## The walk -/

section Walk

/-- **The walk of the hiding verifier.** The hiding batch verifier that accepts, with the
log-strict challenger of a log whose rounds carry the challenges of `f`, a batch within the size
bounds of the profile accepts it with the ideal challenger of `f`, for any commitment schemes. -/
theorem zk_walk {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6ZkBatch l (zkGrammar P key sys) s₀ f)
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hcov : Admissible.batchCoveredOk P.bounds b = true)
    (hstrict : verifyBatchTensorMultiArityZk key.hidingParams iM fM
      (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys b = true) :
    verifyBatchTensorMultiArityZk key.hidingParams iM fM
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys b = true := by
  have hNA := noneAbsorbing_strictLog .v6ZkBatch l
  have hN := boundsLE_boundsMax sys P.bounds
  obtain ⟨hshards, hhdr, hmsgs, hmlen⟩ := Admissible.batchCoveredOk_spec hcov
  set pre := b.preamble with hpre_def
  set m0 : RawMsg := batchFirstMessage sys pre
  rcases hlc : lookupChallenges (strictLog .v6ZkBatch l)
      ((strictLog .v6ZkBatch l).observeAll (some (v6ZkBatchInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := verifyBatchTensorMultiArityZk_of_lookup_none hNA key.hidingParams iM fM
      (some (v6ZkBatchInit key)) sys b (by rw [hlc])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre =
      (β, γ, some sγ) := hlc
  have hs := hstrict
  have e : verifyBatchTensorMultiArityZk key.hidingParams iM fM (strictLog .v6ZkBatch l)
      (some (v6ZkBatchInit key)) sys b =
        ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityZk key.hidingParams iM fM
                (strictLog .v6ZkBatch l) sys (some sγ) β γ x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) := by
    show ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).1
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityZk key.hidingParams iM fM
                (strictLog .v6ZkBatch l) sys
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).2.2
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).1
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).2.1
                x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).1
                (lcOfU (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys pre).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) = _
    rw [hlc0]
  rw [e] at hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
  obtain ⟨⟨hH, hHP⟩, ⟨-, hall⟩, -⟩ := hs
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkTensorMultiArityZk key.hidingParams iM
      fM (strictLog .v6ZkBatch l) sys (some sγ) β γ k pre.headers[k]
      (b.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], b.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk)
      (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOkZk key.hidingParams sys (b.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (b.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (b.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkTensorMultiArityZk at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact headerOk_of_shapeOkZk sys key.hidingParams P.bounds.toBounds hsh ha hl (hhdr _ hm).1
      (hhdr _ hm).2
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  set proof0 := b.proofs[0]'(by omega)
  set claims0 := openingClaimsZk sys proof0 0
  have hshape0 : claimShape claims0 = hidingShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) key.hidingParams
      pre.headers[0].active pre.headers[0].logDegrees := by
    rw [claimShape_openingClaimsZk key.hidingParams sys proof0 hsh0 0, ha0, hl0]
  have hok0 := roundOKZ_chain key hN hNp hPre (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    (claimValues_openingClaimsZk_ne_nil key.hidingParams sys proof0 hsh0 0)
    (finalPoly_ne_of_shardOkTensorMultiArityZk (hshard 0 h0))
  have hsch0 := schedZ_chain key hN hNp hPre
    (ms := shardChainZ m0 β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6ZkBatchInit_eq_absorbing key
  rw [hinit] at hlc
  obtain ⟨hβI, hγI, hA⟩ := prefixU_joint (G := zkGrammar P key sys)
    (ms := shardChainZ m0 β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hβI' : (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).1 = β := hβI
  have hγI' : (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.1 = γ := hγI
  have hA' : RA .v6ZkBatch l (zkGrammar P key sys)
      (shardChainZ m0 β γ 0 proof0 claims0 sys.fri)
      2 [.ext γ] sγ (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.2 := hA
  refine verifyBatchTensorMultiArityZk_of_joint key.hidingParams iM fM
    (strictLog .v6ZkBatch l) (idealChal s₀ f) (some (v6ZkBatchInit key)) UStateTensor.init sys b
    (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro x hx hsx
  rw [hlc0] at hsx ⊢
  obtain ⟨hxh, -⟩ := mem_zip_zipIdx hx
  have hk : x.2 < pre.headers.size := (Array.getElem?_eq_some_iff.mp hxh).1
  exact shardZ_joint hc hN hNp hfslots hslots hPre
    ((Nat.le_of_lt hk).trans (hshards.trans hN.shards)) hxh iM fM x.1.2 rfl rfl hA' hsx

end Walk

end Cryptix.CertiFRI.P3.UnpinnedWalkZk
