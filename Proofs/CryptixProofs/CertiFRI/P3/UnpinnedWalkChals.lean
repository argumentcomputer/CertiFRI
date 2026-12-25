import CryptixProofs.CertiFRI.P3.ByteLinkUnpinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAll

/-!
# The shared out-of-domain point of the walk without stage-1 pinning

The walk of the binary batch verifier (`UnpinnedWalk.unpinned_walk`) shows on its way to the
verdict that the log-strict byte challenger and the ideal challenger sample the same `β`, `γ`
(`prefixU_joint`) and, in every shard, the same `α`, `ζ` (`PinnedWalk.mainChallenges_joint`
inside `shardU_joint`). This file states the equality of the out-of-domain point `ζ` of shard `0`.

## Main results

* `shardU_zeta`: from the states related after `γ`, the `ζ` of an accepted shard is the same under
  the two challengers.
* `unpinned_walk_zeta`, `unpinnedGrammarFam_walk_zeta`: the `ζ` of shard `0` of a batch that the
  verifier accepts with the log-strict challenger, for the grammar of a key and for the family
  grammar of the systems `sys.withFixedCommit d`.
* `byteZeta`: the `ζ` of shard `0` read off a byte-level log by the log-strict challenger from the
  `v6` initial state of the key `keyWith k₀ d`; a function of the log and the batch.
* `byteZeta_eq_zetaOfBatchTensor`: for a key generated from fixed traces, in every state the
  transcript simulator reaches without a bad entry, `byteZeta` is the out-of-domain point
  `zetaOfBatchTensor` of the field-level run against every oracle that agrees with the coordinate
  log.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalkChals

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk PinnedWalkFamily UnpinnedWalk

/-! ## A shard -/

section Shard

variable {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

/-- **The `ζ` of a shard**: from the states related after `γ`, the check of the shard that
accepts with the log-strict challenger samples the same out-of-domain point as the ideal
challenger. -/
theorem shardU_zeta (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {β γ : GoldilocksExt3} {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) (H₁ : MerkleHasher Goldilocks Digest)
    (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = [.ext β])
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Batch l (unpinnedGrammar P key sys) ms0 2 [.ext γ] s t)
    (h : shardOkTensor (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys (some s)
      β γ k hdr proof = true) :
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe (some s)
        (observeNat k)) proof).zeta =
      (mainChallenges (idealChal s₀ f) ((idealChal s₀ f).observe t (observeNat k)) proof).zeta := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hfne := finalPoly_ne_of_shardOkTensor h
  unfold shardOkTensor at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hshape, hact⟩, -⟩, hlog⟩, -, hcheck⟩ := h
  have hact' : hdr.active = proof.active := beq_iff_eq.mp hact
  have hlog' : hdr.logDegrees = proof.logDegrees := beq_iff_eq.mp hlog
  have hobs : (strictLog .v6Batch l).observe (some s) (observeNat k) =
      some (s.observe3 (observeNat k)) := rfl
  rw [hobs] at hcheck ⊢
  set s3 := s.observe3 (observeNat k)
  cases hst : (mainChallenges (strictLog .v6Batch l) (some s3) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesTensor_of_none _ _ sys proof _ β γ _ hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta with hζ
  set claims := openingClaims sys proof ζ with hclaims
  set ms := shardChainU (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hshapeC : claimShape claims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [hclaims, claimShape_openingClaims sys proof hshape ζ, hact', hlog']
  have hok := roundOKU_chain hN hNp key hpre (β := β) (γ := γ) hk proof hh hshapeC
    (claimValues_openingClaims_ne_nil' sys proof hshape ζ) hfne
  have hsch := schedU_chain (T := binaryTail) hN hNp key hpre (ms := ms) rfl hk rfl hh hshapeC
  have hA' : RA .v6Batch l (unpinnedGrammar P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨-, hζ', -⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  exact hζ'

end Shard

/-! ## The out-of-domain point of shard `0` -/

section Walk

/-- **The walk shares `ζ` of shard `0`.** If the binary batch verifier accepts a batch passing
the profile's preamble checks with the log-strict challenger of a log whose rounds carry the
challenges of `f`, the out-of-domain point of shard `0` is the same under the log-strict and the
ideal challenger. -/
theorem unpinned_walk_zeta {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys b = true)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : b.proofs[0]? = some proof) :
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys b.preamble).2.2
        (observeNat 0)) proof).zeta =
      (mainChallenges (idealChal s₀ f) ((idealChal s₀ f).observe
        (lcOfU (idealChal s₀ f) UStateTensor.init sys b.preamble).2.2 (observeNat 0))
        proof).zeta := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hN := boundsLE_boundsMax sys P.bounds
  obtain ⟨hshards, hhdr, hmsgs, hmlen⟩ :=
    Admissible.batchCoveredOk_spec (Profile.preambleOk_spec hpreOk).1
  set pre := b.preamble with hpre_def
  set m0 : RawMsg := batchFirstMessage sys pre
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchTensor_of_lookup_none (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys b (by rw [hlc])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (β, γ, some sγ) :=
    hlc
  have hs := hstrict
  have e : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
      (some (v6BatchInit key)) sys b =
        ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensor (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys (some sγ) β γ x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) := by
    show ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensor (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.2
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.1
                x.2 x.1.1 x.1.2)
            && b.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) = _
    rw [hlc0]
  rw [e] at hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
  obtain ⟨⟨hH, hHP⟩, ⟨-, hall⟩, -⟩ := hs
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkTensor (prunedMmcs H₁)
      (prunedMmcs H₂) (strictLog .v6Batch l) sys (some sγ) β γ k pre.headers[k]
      (b.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], b.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk)
      (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOk sys (b.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (b.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (b.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkTensor at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact headerOk_of hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  -- the shared rounds, read along the chain of shard `0`
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  set proof0 := b.proofs[0]'(by omega)
  set claims0 := openingClaims sys proof0 0
  have hshape0 : claimShape claims0 = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [claimShape_openingClaims sys proof0 hsh0 0, ha0, hl0]
  have hok0 := roundOKU_chain hN hNp key hPre (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    (claimValues_openingClaims_ne_nil' sys proof0 hsh0 0)
    (finalPoly_ne_of_shardOkTensor (hshard 0 h0))
  have hsch0 := schedU_chain (T := binaryTail) hN hNp key hPre
    (ms := shardChainU m0 β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hlc
  obtain ⟨-, -, hA⟩ := prefixU_joint (G := unpinnedGrammar P key sys)
    (ms := shardChainU m0 β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hA' : RA .v6Batch l (unpinnedGrammar P key sys) (shardChainU m0 β γ 0 proof0 claims0 sys.fri)
      2 [.ext γ] sγ (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.2 := hA
  have hp0 : proof = proof0 :=
    Option.some.inj (hp.symm.trans (Array.getElem?_eq_getElem (by omega)))
  rw [hlc0, hp0]
  exact shardU_zeta hc hN hNp hfslots hPre (Nat.zero_le _) (Array.getElem?_eq_getElem h0) H₁ H₂
    proof0 rfl rfl hA' (hshard 0 h0)

/-- **The walk shares `ζ` of shard `0`, for the family grammar and every member of the
family.** -/
theorem unpinnedGrammarFam_walk_zeta {P : Profile} {key key' : Wire.Key}
    {sys : System Goldilocks Digest}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots)
    (s₀ d : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarFam binaryTail P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk (sys.withFixedCommit d) b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) b = true)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : b.proofs[0]? = some proof) :
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
          b.preamble).2.2 (observeNat 0)) proof).zeta =
      (mainChallenges (idealChal s₀ f) ((idealChal s₀ f).observe
        (lcOfU (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) b.preamble).2.2
        (observeNat 0)) proof).zeta :=
  unpinned_walk_zeta (sys := sys.withFixedCommit d) hNp hfslots s₀
    (couplingFacts_of_agrees .v6Batch l
      (unpinnedGrammarFam_agrees key (boundsLE_boundsMax sys P.bounds) hNp hkey d) hc)
    b hpreOk H₁ H₂ hstrict hp

end Walk

/-! ## The out-of-domain point read off the byte-level log -/

section Fixed

open Cryptix.CertiFRI.Oracle.OracleComp ByteLinkHybrid ByteLinkPinnedFixed ByteLinkUnpinnedFixed
  Cryptix.CertiFRI.P3.Wire

/-- **The out-of-domain point of shard `0` read off a byte-level log** by the log-strict
challenger of the `v6` transcript, for the key `keyWith k₀ d` and the batch `b`: the `ζ` of
`mainChallenges` of the proof of shard `0`, from the state after the lookup challenges and the
index `0` of the shard; `0` when the batch has no proof. -/
noncomputable def byteZeta (k₀ : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (d : Digest) (b : Batch) : GoldilocksExt3 :=
  match b.proofs[0]? with
  | none => 0
  | some proof =>
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
      (lcOfU (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
        b.preamble).2.2 (observeNat 0)) proof).zeta

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
  {T : FixedTrace Goldilocks} {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- **The out-of-domain point read off the byte-level log is that of the field-level run**: for
a key generated from fixed traces, in a state the transcript simulator of the family grammar
reaches without a bad entry in either log, from a byte-level log on which the check accepts the
attempt `(d, b)`, `byteZeta` is `zetaOfBatchTensor` of the member `sys.withFixedCommit d` against
every oracle that agrees with the coordinate log. -/
theorem byteZeta_eq_zetaOfBatchTensor (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {a : Digest × Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ l st
      l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : FixedAcceptsBatch P k₀ sys T l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : a.2.proofs[0]? = some proof) :
    byteZeta k₀ sys l a.1 a.2 =
      zetaOfBatchTensor s₀ GoldilocksExt3.starkModel (sys.withFixedCommit a.1) f a.2 := by
  obtain ⟨-, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  simp only [Bool.false_eq_true, ↓reduceIte] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := unpinnedGrammarFam_props binaryTail P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  have e : byteZeta k₀ sys l a.1 a.2 =
      (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ a.1)))
          (sys.withFixedCommit a.1) a.2.preamble).2.2 (observeNat 0)) proof).zeta := by
    unfold byteZeta; rw [hp]
  rw [e, zetaOfBatchTensor_eq_mainChallenges s₀ GoldilocksExt3.starkModel _ f a.2 hp]
  exact unpinnedGrammarFam_walk_zeta (key' := keyWith k₀ a.1) rfl hNp hfslots s₀ a.1 hc a.2
    hs'.1 _ _ hs'.2 hp

end Fixed

end Cryptix.CertiFRI.P3.UnpinnedWalkChals
