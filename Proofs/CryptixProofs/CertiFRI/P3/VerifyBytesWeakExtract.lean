import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardWeakSingle
import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.VerifyBytesWeak
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractBaseTight
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# Straight-line byte-level knowledge soundness of `Profile.verifyBytesWeak`

Lifts the one-shard straight-line byte-level knowledge soundness theorems of
`P3/VerifyBytesUnpinnedExtractBaseTight.lean` to arbitrary quotient-domain bounds
`Stark.shapeOkWith qlog` and instantiates them at `qlog = fun _ => 0` (`Profile.verifyBytesWeak`),
together with their 124.1-bit corollaries via `TightBound.tightBoundE_bits_124_1`.

The byte-level extractors (`extractBytesU`, `extractBytesK`) and base-field validity predicates
(`ExtractedFieldPlainBaseValidBytesU`, `ExtractedPlainBaseValidBytesU`,
`ExtractedFieldPlainBaseValidBytesK`, `ExtractedPlainBaseValidBytesK`) are unchanged from
`P3/VerifyBytesUnpinnedExtract.lean`, `P3/VerifyBytesUnpinnedExtractBase.lean`, and
`P3/VerifyBytesUnpinnedExtractBaseTight.lean`.

## Main results

* `verifyBytesWeak_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_keyed_plain_field_base_{tight,bits_124_1}`
* `verifyBytesWeak_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_keyed_plain_base_unique_{tight,bits_124_1}`
* `verifyBytesWeak_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_noFixed_plain_field_base_{tight,bits_124_1}`
* `verifyBytesWeak_oneShard_knowledge_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_noFixed_plain_base_{tight,bits_124_1}`
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesWeakExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Fri
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk VerifyBytesPinnedKeyed
  VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed VerifyBytesPinnedNoFixed IdealCoords
  TranscriptSim ExtractWords CommitOutputs UnpinnedWalkChals ChainCoupling PinnedWalk
  PinnedWalkFamily VerifyBytesPinnedExtract VerifyBytesUnpinnedExtract TightBound
open Polynomial

private theorem neZero_max32W (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩
attribute [local instance] neZero_max32W

/-! ## Commitments opened by accepting runs under `shapeOkWith qlog` -/

section CommitOutputsWith

theorem commitOutputs_of_verifyBatchTensorWith_of_getElem? {σ F EF D : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
    {qlog : Circuit F → ℕ} {H₁ : MerkleHasher F D} {H₂ : MerkleHasher EF D}
    {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂) C init sys b = true)
    {k : ℕ} {proof : Proof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hp : b.proofs[k]? = some proof) :
    IsHashOutput H₁ proof.stage1Commit ∧ IsHashOutput H₁ proof.stage2Commit ∧
      IsHashOutput H₁ proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  have hk : k < b.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
  have hpk : b.proofs[k] = proof := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hp)
  subst hpk
  simp only [verifyBatchTensorWith, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := h
  have hlen : k < ((b.preamble.headers.toList.zip b.proofs.toList).zipIdx).length := by
    simp [hsz, hk]
  have hs := hall _ (List.getElem_mem hlen)
  simp only [List.getElem_zipIdx, List.getElem_zip, Array.getElem_toList, Nat.zero_add,
    shardOkTensorWith, checkAfterChallengesTensor, Bool.and_eq_true] at hs
  exact forall_commitment_openingClaims sys _ _ fun _ hi =>
    isHashOutput_of_verifyClaimsFromTensor hs.2.2.1.2 hq hi

theorem commitOutputs_of_verifyBatchTensorMultiArityWith_of_getElem? {σ F EF D : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
    {qlog : Circuit F → ℕ} {H₁ : MerkleHasher F D} {H₂ : MerkleHasher EF D}
    {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂) C init sys b = true)
    {k : ℕ} {proof : Proof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hp : b.proofs[k]? = some proof) :
    IsHashOutput H₁ proof.stage1Commit ∧ IsHashOutput H₁ proof.stage2Commit ∧
      IsHashOutput H₁ proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  have hk : k < b.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
  have hpk : b.proofs[k] = proof := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hp)
  subst hpk
  simp only [verifyBatchTensorMultiArityWith, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := h
  have hlen : k < ((b.preamble.headers.toList.zip b.proofs.toList).zipIdx).length := by
    simp [hsz, hk]
  have hs := hall _ (List.getElem_mem hlen)
  simp only [List.getElem_zipIdx, List.getElem_zip, Array.getElem_toList, Nat.zero_add,
    shardOkTensorMultiArityWith, checkAfterChallengesTensorMultiArity, Bool.and_eq_true] at hs
  exact forall_commitment_openingClaims sys _ _ fun _ hi =>
    isHashOutput_of_verifyClaimsFromTensorMultiArity hs.2.2.1.2 hq hi

end CommitOutputsWith

/-! ## Shared out-of-domain point under `shapeOkWith qlog` -/

section WalkZetaWith

theorem shardU_zetaWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {l : Log ByteAns} {fslots slots : ℕ} {s₀ : Digest}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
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
    (h : shardOkTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys (some s)
      β γ k hdr proof = true) :
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe (some s)
        (observeNat k)) proof).zeta =
      (mainChallenges (idealChal s₀ f) ((idealChal s₀ f).observe t (observeNat k)) proof).zeta := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hfne := finalPoly_ne_of_shardOkTensorWith (qlog := qlog) h
  unfold shardOkTensorWith at h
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
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta
  set claims := openingClaims sys proof ζ
  set ms := shardChainU (batchFirstMessage sys pre) β γ k proof claims sys.fri
  have hshapeC : claimShape claims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [claimShape_openingClaimsWith (qlog := qlog) sys proof hshape ζ, hact', hlog']
  have hok := roundOKU_chain hN hNp key hpre (β := β) (γ := γ) hk proof hh hshapeC
    (claimValues_openingClaims_ne_nil'With (qlog := qlog) sys proof hshape ζ) hfne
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

theorem unpinned_walk_zetaWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (s₀ : Digest) {l : Log ByteAns}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (b : Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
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
  set pre := b.preamble
  set m0 : RawMsg := batchFirstMessage sys pre
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchTensor_of_lookup_noneWith (qlog := qlog) (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys b (by rw [hlc])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (β, γ, some sγ) := hlc
  have hs := hstrict
  have e : verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
      (some (v6BatchInit key)) sys b =
        ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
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
              (fun x => shardOkTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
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
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkTensorWith qlog (prunedMmcs H₁)
      (prunedMmcs H₂) (strictLog .v6Batch l) sys (some sγ) β γ k pre.headers[k]
      (b.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], b.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk) (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOkWith qlog sys (b.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (b.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (b.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkTensorWith at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact headerOk_ofWith (qlog := qlog) hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  set proof0 := b.proofs[0]'(by omega)
  set claims0 := openingClaims sys proof0 0
  have hshape0 : claimShape claims0 = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [claimShape_openingClaimsWith (qlog := qlog) sys proof0 hsh0 0, ha0, hl0]
  have hok0 := roundOKU_chain hN hNp key hPre (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    (claimValues_openingClaims_ne_nil'With (qlog := qlog) sys proof0 hsh0 0)
    (finalPoly_ne_of_shardOkTensorWith (qlog := qlog) (hshard 0 h0))
  have hsch0 := schedU_chain (T := binaryTail) hN hNp key hPre
    (ms := shardChainU m0 β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hlc
  obtain ⟨-, -, hA⟩ := prefixU_joint (G := unpinnedGrammar P key sys)
    (ms := shardChainU m0 β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hp0 : proof = proof0 :=
    Option.some.inj (hp.symm.trans (Array.getElem?_eq_getElem (by omega)))
  rw [hlc0, hp0]
  exact shardU_zetaWith (qlog := qlog) hc hN hNp hfslots hPre (Nat.zero_le _)
    (Array.getElem?_eq_getElem h0) H₁ H₂ proof0 rfl rfl hA (hshard 0 h0)

theorem shardUM_zetaWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {l : Log ByteAns} {fslots slots : ℕ} {s₀ : Digest}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarM P key sys) s₀ f)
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
    (hA : RA .v6Batch l (unpinnedGrammarM P key sys) ms0 2 [.ext γ] s t)
    (h : shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
      sys (some s) β γ k hdr proof = true) :
    (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe (some s)
        (observeNat k)) proof).zeta =
      (mainChallenges (idealChal s₀ f) ((idealChal s₀ f).observe t (observeNat k)) proof).zeta := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hfne := finalPoly_ne_of_shardOkTensorMultiArityWith (qlog := qlog) h
  unfold shardOkTensorMultiArityWith at h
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
    rw [hNA.checkAfterChallengesTensorMultiArity_of_none _ _ sys proof _ β γ _ hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta
  set claims := openingClaims sys proof ζ
  set ms := shardChainUM (batchFirstMessage sys pre) β γ k proof claims sys.fri
  have hshapeC : claimShape claims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [claimShape_openingClaimsWith (qlog := qlog) sys proof hshape ζ, hact', hlog']
  have hok := roundOKUM_chain hN hNp key hpre (β := β) (γ := γ) hk proof hh hshapeC
    (claimValues_openingClaims_ne_nil'With (qlog := qlog) sys proof hshape ζ) hfne
  have hsch := schedU_chain (T := multiTail) hN hNp key hpre (ms := ms) rfl hk rfl hh hshapeC
  have hA' : RA .v6Batch l (unpinnedGrammarM P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨-, hζ', -⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  exact hζ'

theorem unpinnedM_walk_zetaWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (s₀ : Digest) {l : Log ByteAns}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammarM P key sys) s₀ f)
    (b : Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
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
  set pre := b.preamble
  set m0 : RawMsg := batchFirstMessage sys pre
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchTensorMultiArity_of_lookup_noneWith (qlog := qlog) (prunedMmcs H₁)
      (prunedMmcs H₂) (some (v6BatchInit key)) sys b (by rw [hlc])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (β, γ, some sγ) := hlc
  have hs := hstrict
  have e : verifyBatchTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys b =
        ((pre.headers.size != 0 && pre.headers.size == b.proofs.size)
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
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
              (fun x => shardOkTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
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
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkTensorMultiArityWith qlog (prunedMmcs H₁)
      (prunedMmcs H₂) (strictLog .v6Batch l) sys (some sγ) β γ k pre.headers[k]
      (b.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], b.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk) (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOkWith qlog sys (b.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (b.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (b.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkTensorMultiArityWith at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact headerOk_ofWith (qlog := qlog) hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  set proof0 := b.proofs[0]'(by omega)
  set claims0 := openingClaims sys proof0 0
  have hshape0 : claimShape claims0 = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [claimShape_openingClaimsWith (qlog := qlog) sys proof0 hsh0 0, ha0, hl0]
  have hok0 := roundOKUM_chain hN hNp key hPre (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    (claimValues_openingClaims_ne_nil'With (qlog := qlog) sys proof0 hsh0 0)
    (finalPoly_ne_of_shardOkTensorMultiArityWith (qlog := qlog) (hshard 0 h0))
  have hsch0 := schedU_chain (T := multiTail) hN hNp key hPre
    (ms := shardChainUM m0 β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hlc
  obtain ⟨-, -, hA⟩ := prefixU_joint (G := unpinnedGrammarM P key sys)
    (ms := shardChainUM m0 β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hp0 : proof = proof0 :=
    Option.some.inj (hp.symm.trans (Array.getElem?_eq_getElem (by omega)))
  rw [hlc0, hp0]
  exact shardUM_zetaWith (qlog := qlog) hc hN hNp hfslots hPre (Nat.zero_le _)
    (Array.getElem?_eq_getElem h0) H₁ H₂ proof0 rfl rfl hA (hshard 0 h0)

theorem byteZeta_eq_zetaOfBatchTensorWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {fslots slots : ℕ}
    [NeZero fslots] [NeZero slots] (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {a : Digest × Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ l st
      l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : a.2.proofs[0]? = some proof) :
    byteZeta k₀ sys l a.1 a.2 =
      zetaOfBatchTensor s₀ starkModel (sys.withFixedCommit a.1) f a.2 := by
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
  rw [e, zetaOfBatchTensor_eq_mainChallenges s₀ starkModel _ f a.2 hp]
  exact unpinned_walk_zetaWith (qlog := qlog) (sys := sys.withFixedCommit a.1) hNp hfslots s₀
    (couplingFacts_of_agrees .v6Batch l
      (unpinnedGrammarFam_agrees k₀ (boundsLE_boundsMax sys P.bounds) hNp rfl a.1) hc)
    a.2 hs'.1 _ _ hs'.2 hp

theorem byteZeta_eq_zetaOfBatchTensorMultiWith {qlog : Circuit Goldilocks → ℕ} {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {fslots slots : ℕ}
    [NeZero fslots] [NeZero slots] (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {a : Digest × Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀ l st
      l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : a.2.proofs[0]? = some proof) :
    byteZeta k₀ sys l a.1 a.2 =
      zetaOfBatchTensorMulti s₀ starkModel (sys.withFixedCommit a.1) f a.2 := by
  obtain ⟨-, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  simp only [↓reduceIte] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := unpinnedGrammarFam_props multiTail P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  have e : byteZeta k₀ sys l a.1 a.2 =
      (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ a.1)))
          (sys.withFixedCommit a.1) a.2.preamble).2.2 (observeNat 0)) proof).zeta := by
    unfold byteZeta; rw [hp]
  rw [e, zetaOfBatchTensorMulti_eq_mainChallenges s₀ starkModel _ f a.2 hp]
  exact unpinnedM_walk_zetaWith (qlog := qlog) (sys := sys.withFixedCommit a.1) hNp hfslots s₀
    (couplingFacts_of_agrees .v6Batch l
      (unpinnedGrammarFam_agrees k₀ (boundsLE_boundsMax sys P.bounds) hNp rfl a.1) hc)
    a.2 hs'.1 _ _ hs'.2 hp

theorem byteZetaK_eq_zetaOfBatchTensorWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (hma : P.multiArity = false) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (s₀ : Digest) {l st l' L} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammar P key sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : StrictAcceptsBatchWith qlog P key sys l b)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : b.proofs[0]? = some proof) :
    byteZetaK key sys l b = zetaOfBatchTensor s₀ starkModel sys f b := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) h₁ h₂ h₃
    l st l' L f hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  have e : byteZetaK key sys l b =
      (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys b.preamble).2.2
          (observeNat 0)) proof).zeta := by
    unfold byteZetaK; rw [hp]
  rw [e, zetaOfBatchTensor_eq_mainChallenges s₀ starkModel sys f b hp]
  exact unpinned_walk_zetaWith (qlog := qlog) hNp hfslots s₀ hc b hs.1 _ _ hs.2 hp

theorem byteZetaK_eq_zetaOfBatchTensorMultiWith {qlog : Circuit Goldilocks → ℕ} {P : Profile}
    {key : Key} {sys : System Goldilocks Digest} {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (s₀ : Digest) {l st l' L} {b : Batch}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (unpinnedGrammarM P key sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : StrictAcceptsBatchWith qlog P key sys l b)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y)
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hp : b.proofs[0]? = some proof) :
    byteZetaK key sys l b = zetaOfBatchTensorMulti s₀ starkModel sys f b := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) h₁ h₂ h₃
    l st l' L f hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  have e : byteZetaK key sys l b =
      (mainChallenges (strictLog .v6Batch l) ((strictLog .v6Batch l).observe
        (lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys b.preamble).2.2
          (observeNat 0)) proof).zeta := by
    unfold byteZetaK; rw [hp]
  rw [e, zetaOfBatchTensorMulti_eq_mainChallenges s₀ starkModel sys f b hp]
  exact unpinnedM_walk_zetaWith (qlog := qlog) hNp hfslots s₀ hc b hs.1 _ _ hs.2 hp

theorem fixedKeySoundWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (hma : P.multiArity = false) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L b, Reach DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammar P key sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      StrictAcceptsBatchWith qlog P key sys l b →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f b = true := by
  intro l st l' L b hr hco hb hb' hacc f hf
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) h₁ h₂ h₃
    l st l' L f hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  exact unpinned_walkWith (qlog := qlog) hNp hfslots hslots s₀ hc b hs.1 _ _ hs.2

theorem fixedKeySoundMWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (hma : P.multiArity = true) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L b, Reach DigestWords.digestWords .v6Batch (unpinnedGrammarM P key sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammarM P key sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      StrictAcceptsBatchWith qlog P key sys l b →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f b = true := by
  intro l st l' L b hr hco hb hb' hacc f hf
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props multiTail P key sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) h₁ h₂ h₃
    l st l' L f hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [↓reduceIte] at hs
  exact unpinnedM_walkWith (qlog := qlog) hNp hfslots hslots s₀ hc b hs.1 _ _ hs.2

end WalkZetaWith

/-! ## Acceptance and base-field validity under `shapeOkWith qlog` -/

section AcceptWith

private theorem logMaxHeight_le_of_batchCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (hchk : P.batchCheckOfWith qlog key sys G b = true) {i : ℕ}
    {hdr : ShardHeader Goldilocks Digest} (hh : b.preamble.headers[i]? = some hdr) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  cases hm : P.multiArity
  · simp only [Profile.batchCheckOfWith, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      verifyBatchOfWith, verifyBatchTensorWith, List.all_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨-, ⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hchk
    have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
    have hi : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have h := hall ((hdr, b.proofs[i]), i) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
    simp only [shardOkTensorWith, checkAfterChallengesTensor, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -, ⟨⟨-, -⟩, hver⟩, -⟩ := h
    rw [hactive, hlogs]
    simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at hver
    have htwo := logMaxHeight_le_of_shapeOk' hver.2.1
    rwa [claimShape_openingClaimsWith (qlog := qlog) sys _ hshape] at htwo
  · simp only [Profile.batchCheckOfWith, hm, ↓reduceIte, Bool.and_eq_true,
      verifyBatchMultiArityOfWith, verifyBatchTensorMultiArityWith, List.all_eq_true, bne_iff_ne,
      ne_eq] at hchk
    obtain ⟨-, ⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hchk
    have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
    have hi : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have h := hall ((hdr, b.proofs[i]), i) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
    simp only [shardOkTensorMultiArityWith, checkAfterChallengesTensorMultiArity, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -, ⟨⟨-, -⟩, hver⟩, -⟩ := h
    rw [hactive, hlogs]
    simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
      verifyFromTensorWithSchedule, Bool.and_eq_true] at hver
    have htwo := logMaxHeight_le_of_shapeOkMultiArity' hver.2.1
    rwa [claimShape_openingClaimsWith (qlog := qlog) sys _ hshape] at htwo

private theorem heights_of_batchCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (hchk : P.batchCheckOfWith qlog key sys G b = true) :
    ∀ q ∈ shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨hmem, hp⟩ := mem_shardPairs_iff.mp hq
  cases hm : P.multiArity
  · simp only [Profile.batchCheckOfWith, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      verifyBatchOfWith, verifyBatchTensorWith, List.all_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨-, ⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hchk
    have hi : q.1 < b.proofs.size := (beq_iff_eq.mp hszb) ▸ (Array.getElem?_eq_some_iff.mp hmem).1
    have h := hall ((q.2.1, b.proofs[q.1]), q.1) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hmem, Array.getElem?_eq_getElem hi⟩)
    simp only [shardOkTensorWith, Bool.and_eq_true, beq_iff_eq] at h
    exact heights_of_shapeOkWith (qlog := qlog) h.1.1.1.1 h.1.1.1.2 h.1.2 _ hp
  · simp only [Profile.batchCheckOfWith, hm, ↓reduceIte, Bool.and_eq_true,
      verifyBatchMultiArityOfWith, verifyBatchTensorMultiArityWith, List.all_eq_true, bne_iff_ne,
      ne_eq] at hchk
    obtain ⟨-, ⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hchk
    have hi : q.1 < b.proofs.size := (beq_iff_eq.mp hszb) ▸ (Array.getElem?_eq_some_iff.mp hmem).1
    have h := hall ((q.2.1, b.proofs[q.1]), q.1) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hmem, Array.getElem?_eq_getElem hi⟩)
    simp only [shardOkTensorMultiArityWith, Bool.and_eq_true, beq_iff_eq] at h
    exact heights_of_shapeOkWith (qlog := qlog) h.1.1.1.1 h.1.1.1.2 h.1.2 _ hp

private theorem preOk_of_batchCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (hchk : P.batchCheckOfWith qlog key sys G b = true) :
    PreOk sys P.bounds.toBounds b.preamble := by
  have hcov : BatchCoveredPruned P.bounds.toBounds b := by
    simp only [Profile.batchCheckOfWith, Bool.and_eq_true] at hchk
    exact Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hchk.1).1
  refine ⟨hcov.shards, fun hdr hmem => ?_, hcov.messages, hcov.message_len⟩
  obtain ⟨i, hh⟩ := Array.mem_iff_getElem?.mp hmem
  have hc := hcov.claims hdr hmem
  cases hm : P.multiArity
  · simp only [Profile.batchCheckOfWith, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      verifyBatchOfWith, verifyBatchTensorWith, List.all_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨-, ⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hchk
    have hi : i < b.proofs.size := (beq_iff_eq.mp hszb) ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have h := hall ((hdr, b.proofs[i]), i) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
    simp only [shardOkTensorWith, Bool.and_eq_true, beq_iff_eq] at h
    exact headerOk_of_shardOkSWith (qlog := qlog) sys P.bounds.toBounds h.1.1.1.1 h.1.1.1.2 h.1.2
      hc.1 hc.2
  · simp only [Profile.batchCheckOfWith, hm, ↓reduceIte, Bool.and_eq_true,
      verifyBatchMultiArityOfWith, verifyBatchTensorMultiArityWith, List.all_eq_true, bne_iff_ne,
      ne_eq] at hchk
    obtain ⟨-, ⟨-, hszb⟩, ⟨-, hall⟩, -⟩ := hchk
    have hi : i < b.proofs.size := (beq_iff_eq.mp hszb) ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have h := hall ((hdr, b.proofs[i]), i) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
    simp only [shardOkTensorMultiArityWith, Bool.and_eq_true, beq_iff_eq] at h
    exact headerOk_of_shardOkSWith (qlog := qlog) sys P.bounds.toBounds h.1.1.1.1 h.1.1.1.2 h.1.2
      hc.1 hc.2

private theorem oneShard_of_verifyBytesOfWith {qlog : Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest}
    (hdec : decodeKey vkBytes = some key) (hks : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) {G : DomainSep.KeyedInput → Digest}
    (hacc : P.verifyBytesOfWith qlog G vkBytes claimsBytes messagesBytes proofBytes = true)
    {hdr : ShardHeader Goldilocks Digest}
    (hh : (batchOf proofBytes).preamble.headers[0]? = some hdr) :
    sys.fri = P.fri ∧ (batchOf proofBytes).preamble.headers = #[hdr] ∧
      logMaxHeight sys.fri.logBlowup
          (starkShape sys starkModel.extData.d hdr.active hdr.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) ∧
      ∀ q ∈ shardPairs (batchOf proofBytes).preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  obtain ⟨-, key', sys', -, -, b, hk, hs, hf, -, -, hb, hcov, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
  rw [hdec] at hk; cases hk
  rw [hks] at hs; cases hs
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  rw [hbo] at hh ⊢
  have hsz : b.preamble.headers.size = 1 := by
    have h1 := hcov.shards
    simp only [BatchBounds.toBounds, hshards1] at h1
    have h0 := (Array.getElem?_eq_some_iff.mp hh).1
    omega
  have hhdr1 : b.preamble.headers = #[hdr] := by
    cases hb' : b.preamble.headers with
    | mk l =>
      cases l with
      | nil => simp [hb'] at hsz
      | cons a t =>
        cases t with
        | nil =>
          simp only [hb'] at hh
          have hax : a = hdr := Option.some.inj hh
          subst hax; rfl
        | cons _ _ => simp [hb'] at hsz
  exact ⟨hf, hhdr1, logMaxHeight_le_of_batchCheckOfWith hchk hh, heights_of_batchCheckOfWith hchk⟩

private theorem extractedFieldPlainBaseValidBytesU_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {d : Digest} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (hv : ExtractedFieldValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, hheights⟩ :=
    oneShard_of_verifyBytesOfWith (hdec d) (hsys d) hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ (sys.withFixedCommit d).fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesUOf hhdr hp hball htwo hθ'
  have hpw := hv.1.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem extractedPlainBaseValidBytesU_of_validWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {d : Digest} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (hv : ExtractedValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes)) :
    ExtractedPlainBaseValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, hheights⟩ :=
    oneShard_of_verifyBytesOfWith (hdec d) (hsys d) hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ (sys.withFixedCommit d).fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesUOf hhdr hp hball htwo hθ'
  have hint : IntWitness starkModel sys T (oneShardBounds sys P.bounds)
      (batchOf proofBytes).preamble (extractBytesUOf k₀ sys θ l d (batchOf proofBytes)) := hv.1
  have hpw := hint.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem extractedFieldPlainBaseValidBytesK_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyBytesOfWith qlog G (encodeKey key) claimsBytes messagesBytes proofBytes = true)
    (hv : ExtractedFieldValidBytesK key sys T P.bounds θ l (batchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytesK key sys T P.bounds θ l (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, hheights⟩ := oneShard_of_verifyBytesOfWith hdec hks hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesKOf hhdr hp hball htwo hθ'
  have hpw := hv.1.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem extractedPlainBaseValidBytesK_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyBytesOfWith qlog G (encodeKey key) claimsBytes messagesBytes proofBytes = true)
    (hv : ExtractedFieldValidBytesK key sys T P.bounds θ l (batchOf proofBytes)) :
    ExtractedPlainBaseValidBytesK key sys T P.bounds θ l (batchOf proofBytes) := by
  obtain ⟨hdr, proof, hh, hp, hball, -, -⟩ := hv.2
  obtain ⟨hf, hhdr, htwo, hheights⟩ := oneShard_of_verifyBytesOfWith hdec hks hshards1 hacc hh
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesKOf hhdr hp hball htwo hθ'
  obtain ⟨-, key', sys', expected, msgs, b, hk', hs', -, -, -, hb, -, hchk, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
  rw [hdec] at hk'; cases hk'
  rw [hks] at hs'; cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  have hpre : PreOk sys P.bounds.toBounds (batchOf proofBytes).preamble := by
    rw [hbo]; exact preOk_of_batchCheckOfWith hchk
  have hst : Model.statementOk sys (Model.preambleClaims (batchOf proofBytes).preamble)
      (batchOf proofBytes).preamble.messages = true := by
    have h := Profile.statementAdmitted_spec hadmit hstmt
    rw [← hcl, ← hml, batchClaims_eq] at h
    rw [hbo]; exact h
  obtain ⟨hdeg, hfix, hcons, -, hbal⟩ := hv.1
  have := fp3Model_charP
  have hint : IntWitness starkModel sys T (oneShardBounds sys P.bounds)
      (batchOf proofBytes).preamble (extractBytesKOf key sys θ l (batchOf proofBytes)) :=
    statementWitness_of_fieldWitness hpre hhdr ⟨hdeg, hfix, hcons, hbal⟩ hkey hst
  have hpw := hint.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight hhdr htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

end AcceptWith

/-! ## Deterministic cores and generic tight lifts under `shapeOkWith qlog` -/

section CoreWith

private theorem exists_ne_digestW (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

private noncomputable def avoidW (l : Log ByteAns) (v : Digest) :
    DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoidW_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoidW l v x = y :=
  fun x y h => by simp [avoidW, h]

private theorem answer_of_isHashOutputW {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Batch (avoidW l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoidW, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoidW, hlx, Option.getD_some] at hx
    rw [hx]

private theorem extractedFieldValidBytesU_of_goodValidWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {Tl : FriTail} {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {b : Batch} {s₀ : Digest}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarFam Tl P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hacc : FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T lb (d, b))
    (hnoHit : ¬ HasBad (JointHit s₀ (spongeStepDigests (F := Goldilocks) (EF := GoldilocksExt3))
      (starkSpongeMaxSteps P.bounds.toBounds 32)) L'')
    (hpre : L <+: L'')
    (hqn : 0 < sys.fri.numQueries)
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hh : b.preamble.headers[0]? = some hdr) (hp : b.proofs[0]? = some proof)
    (hhdr1 : b.preamble.headers = #[hdr])
    (hpre' : PreOk (sys.withFixedCommit d) P.bounds.toBounds b.preamble)
    (hst1 : hdr.stage1Commit = proof.stage1Commit)
    {ζ : GoldilocksExt3} (hz : byteZeta k₀ sys lb d b = ζ)
    (hex : ∃ W : ShardTuple (sys.withFixedCommit d) hdr.active (fun c => w12 c + qwOf starkModel c)
        Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (starkModel.baseRows (spongeCommittedRow L''))
        hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel (sys.withFixedCommit d) hdr.active hdr.logDegrees proof ζ W)
    (hW : ∀ W : ShardTuple (sys.withFixedCommit d) hdr.active (fun c => w12 c + qwOf starkModel c)
        Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (starkModel.baseRows (spongeCommittedRow L''))
        hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) W →
      OpensTo starkModel (sys.withFixedCommit d) hdr.active hdr.logDegrees proof ζ W →
      OneShardFieldWitness starkModel sys T b.preamble
          (oneShardTuple (sys.withFixedCommit d) hdr
            (projShard12 starkModel (sys.withFixedCommit d) W)) ∧
        ∀ U : ShardTuple (sys.withFixedCommit d) hdr.active w01 Fp3Model,
          InShardBall starkModel (sys.withFixedCommit d)
            (starkModel.baseRows (spongeCommittedRow L'')) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          (∀ i j, (U i j).eval (starkModel.ext.toModel ζ) =
            (projShard01 (sys.withFixedCommit d)
              (projShard12 starkModel (sys.withFixedCommit d) W) i j).eval
              (starkModel.ext.toModel ζ)) →
          U = projShard01 (sys.withFixedCommit d)
            (projShard12 starkModel (sys.withFixedCommit d) W)) :
    ExtractedFieldValidBytesU k₀ sys T P.bounds θ lb d b := by
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := max 32 (fslotsBound sys 3))
          (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) proof.quotientCommit := by
    intro v
    have hs := hacc.2 (avoidW lb v) (avoidW_agrees lb v)
    cases hm : P.multiArity
    · rw [hm, Bool.and_eq_true] at hs
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨h₁, h₂, h₃, -⟩ := commitOutputs_of_verifyBatchTensorWith_of_getElem? (qlog := qlog)
        (H₁ := baseHasherOf .v6Batch (avoidW lb v)) (H₂ := ext3HasherOf .v6Batch (avoidW lb v))
        (sys := sys.withFixedCommit d) hqn hs.2 hp
      exact ⟨h₁, h₂, h₃⟩
    · rw [hm, Bool.and_eq_true] at hs
      simp only [↓reduceIte] at hs
      obtain ⟨h₁, h₂, h₃, -⟩ := commitOutputs_of_verifyBatchTensorMultiArityWith_of_getElem?
        (qlog := qlog) (H₁ := baseHasherOf .v6Batch (avoidW lb v))
        (H₂ := ext3HasherOf .v6Batch (avoidW lb v)) (sys := sys.withFixedCommit d) hqn hs.2 hp
      exact ⟨h₁, h₂, h₃⟩
  have hc1 : ∃ x, lb.dlookup x = some proof.stage1Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW proof.stage1Commit
    exact answer_of_isHashOutputW hv (hout v).1
  have hc2 : ∃ x, lb.dlookup x = some proof.stage2Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW proof.stage2Commit
    exact answer_of_isHashOutputW hv (hout v).2.1
  have hc3 : ∃ x, lb.dlookup x = some proof.quotientCommit ∧
      ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW proof.quotientCommit
    exact answer_of_isHashOutputW hv (hout v).2.2
  have hkeyD : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW d
    have h : Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch (avoidW lb v))
        (fixedMatsF starkModel sys T) = d := hacc.1 (avoidW lb v) (avoidW_agrees lb v)
    refine answer_of_isHashOutputW hv ?_
    rw [← h]; exact isHashOutput_root _ _
  have h3 : ∀ root, (sys.withFixedCommit d).preprocessedCommit = some root →
      byteRowsU sys lb root = starkModel.baseRows (spongeCommittedRow L'') root := by
    intro root hroot; cases hroot; exact baseRows_congr _ (hrows d hkeyD).symm
  have hs1 : byteRowsU sys lb hdr.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') hdr.stage1Commit := by
    rw [hst1]; exact baseRows_congr _ (hrows _ hc1).symm
  have hs2 : byteRowsU sys lb proof.stage2Commit =
      starkModel.baseRows (spongeCommittedRow L'') proof.stage2Commit :=
    baseRows_congr _ (hrows _ hc2).symm
  have hs3 : byteRowsU sys lb proof.quotientCommit =
      starkModel.baseRows (spongeCommittedRow L'') proof.quotientCommit :=
    baseRows_congr _ (hrows _ hc3).symm
  have hball : ∀ W : ShardTuple (sys.withFixedCommit d) hdr.active
      (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys lb) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W ↔
        InShardBall starkModel (sys.withFixedCommit d)
          (starkModel.baseRows (spongeCommittedRow L'')) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W :=
    fun W => inShardBall_congr hs1 hs2 hs3 h3
  have hspec : InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys lb) hdr.active
        hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) (extractTupleU k₀ sys θ lb d b hdr proof) ∧
      OpensTo starkModel (sys.withFixedCommit d) hdr.active hdr.logDegrees proof
        (byteZeta k₀ sys lb d b) (extractTupleU k₀ sys θ lb d b hdr proof) := by
    refine openSelect_spec ?_
    obtain ⟨W, hWb, hWo⟩ := hex
    exact ⟨W, (hball W).mpr hWb, by rw [hz]; exact hWo⟩
  obtain ⟨hWB, hWO⟩ := hspec
  have hWO' := hWO; rw [hz] at hWO'
  obtain ⟨hwit, huniq⟩ := hW _ ((hball _).mp hWB) hWO'
  have hext : extractBytesUOf k₀ sys θ lb d b = oneShardTuple (sys.withFixedCommit d) hdr
      (projShard12 starkModel (sys.withFixedCommit d)
        (extractTupleU k₀ sys θ lb d b hdr proof)) := by
    unfold extractBytesUOf; rw [hh, hp]
  have hpreS : PreOk sys P.bounds.toBounds b.preamble :=
    ⟨hpre'.shards, fun h hm => ⟨(hpre'.header h hm).active, (hpre'.header h hm).logDegrees,
      (hpre'.header h hm).logDegree_le, (hpre'.header h hm).claims,
      (hpre'.header h hm).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  refine ⟨Cryptix.CertiFRI.Exec.Stark.fieldWitness_of_oneShardFieldWitness hpreS hhdr1 (by rw [hext]; exact hwit),
    hdr, proof, hh, hp, hWB, hWO, fun U hU hev => ?_⟩
  refine huniq U ((inShardBall01_congr hs1 h3).mp hU) ?_
  rw [← hz]; exact hev

private theorem extractedFieldValidBytesK_of_goodValidWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {Tl : FriTail} {θ : ℝ} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {b : Batch} {s₀ : Digest}
    (hr : Reach DigestWords.digestWords .v6Batch (unpinnedGrammarWith Tl P k sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hacc : StrictAcceptsBatchWith qlog P k sys lb b)
    (hnoHit : ¬ HasBad (JointHit s₀ (spongeStepDigests (F := Goldilocks) (EF := GoldilocksExt3))
      (starkSpongeMaxSteps P.bounds.toBounds 32)) L'')
    (hpre : L <+: L'')
    (hqn : 0 < sys.fri.numQueries)
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hh : b.preamble.headers[0]? = some hdr) (hp : b.proofs[0]? = some proof)
    (hhdr1 : b.preamble.headers = #[hdr])
    (hpre' : PreOk sys P.bounds.toBounds b.preamble)
    (hst1 : hdr.stage1Commit = proof.stage1Commit)
    {ζ : GoldilocksExt3} (hz : byteZetaK k sys lb b = ζ)
    (hex : ∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
        hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel sys hdr.active hdr.logDegrees proof ζ W)
    (hW : ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
        hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) W →
      OpensTo starkModel sys hdr.active hdr.logDegrees proof ζ W →
      OneShardFieldWitness starkModel sys T b.preamble
          (oneShardTuple sys hdr (projShard12 starkModel sys W)) ∧
        ∀ U : ShardTuple sys hdr.active w01 Fp3Model,
          InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
            hdr.logDegrees hdr.stage1Commit default default θ w01 U →
          (∀ i j, (U i j).eval (starkModel.ext.toModel ζ) =
            (projShard01 sys (projShard12 starkModel sys W) i j).eval
              (starkModel.ext.toModel ζ)) →
          U = projShard01 sys (projShard12 starkModel sys W)) :
    ExtractedFieldValidBytesK k sys T P.bounds θ lb b := by
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := max 32 (fslotsBound sys 3))
          (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) proof.quotientCommit ∧
        ∀ c, sys.preprocessedCommit = some c →
          IsHashOutput (baseHasherOf .v6Batch (avoidW lb v)) c := by
    intro v
    have hs := hacc (avoidW lb v) (avoidW_agrees lb v)
    cases hm : P.multiArity
    · rw [hm, Bool.and_eq_true] at hs
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exact commitOutputs_of_verifyBatchTensorWith_of_getElem? (qlog := qlog)
        (H₁ := baseHasherOf .v6Batch (avoidW lb v)) (H₂ := ext3HasherOf .v6Batch (avoidW lb v))
        (sys := sys) hqn hs.2 hp
    · rw [hm, Bool.and_eq_true] at hs
      simp only [↓reduceIte] at hs
      exact commitOutputs_of_verifyBatchTensorMultiArityWith_of_getElem? (qlog := qlog)
        (H₁ := baseHasherOf .v6Batch (avoidW lb v)) (H₂ := ext3HasherOf .v6Batch (avoidW lb v))
        (sys := sys) hqn hs.2 hp
  have hc1 : ∃ x, lb.dlookup x = some proof.stage1Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW proof.stage1Commit
    exact answer_of_isHashOutputW hv (hout v).1
  have hc2 : ∃ x, lb.dlookup x = some proof.stage2Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW proof.stage2Commit
    exact answer_of_isHashOutputW hv (hout v).2.1
  have hc3 : ∃ x, lb.dlookup x = some proof.quotientCommit ∧
      ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestW proof.quotientCommit
    exact answer_of_isHashOutputW hv (hout v).2.2.1
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      byteRowsU sys lb root = starkModel.baseRows (spongeCommittedRow L'') root := by
    intro root hroot
    obtain ⟨v, hv⟩ := exists_ne_digestW root
    exact baseRows_congr _ (hrows root (answer_of_isHashOutputW hv ((hout v).2.2.2 root hroot))).symm
  have hs1 : byteRowsU sys lb hdr.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') hdr.stage1Commit := by
    rw [hst1]; exact baseRows_congr _ (hrows _ hc1).symm
  have hs2 : byteRowsU sys lb proof.stage2Commit =
      starkModel.baseRows (spongeCommittedRow L'') proof.stage2Commit :=
    baseRows_congr _ (hrows _ hc2).symm
  have hs3 : byteRowsU sys lb proof.quotientCommit =
      starkModel.baseRows (spongeCommittedRow L'') proof.quotientCommit :=
    baseRows_congr _ (hrows _ hc3).symm
  have hball : ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (byteRowsU sys lb) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W ↔
        InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L'')) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W :=
    fun W => inShardBall_congr hs1 hs2 hs3 h3
  have hspec : InShardBall starkModel sys (byteRowsU sys lb) hdr.active hdr.logDegrees
        hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
        (fun c => w12 c + qwOf starkModel c) (extractTupleK k sys θ lb b hdr proof) ∧
      OpensTo starkModel sys hdr.active hdr.logDegrees proof (byteZetaK k sys lb b)
        (extractTupleK k sys θ lb b hdr proof) := by
    refine openSelect_spec ?_
    obtain ⟨W, hWb, hWo⟩ := hex
    exact ⟨W, (hball W).mpr hWb, by rw [hz]; exact hWo⟩
  obtain ⟨hWB, hWO⟩ := hspec
  have hWO' := hWO; rw [hz] at hWO'
  obtain ⟨hwit, huniq⟩ := hW _ ((hball _).mp hWB) hWO'
  have hext : extractBytesKOf k sys θ lb b = oneShardTuple sys hdr
      (projShard12 starkModel sys (extractTupleK k sys θ lb b hdr proof)) := by
    unfold extractBytesKOf; rw [hh, hp]
  refine ⟨Cryptix.CertiFRI.Exec.Stark.fieldWitness_of_oneShardFieldWitness hpre' hhdr1 (by rw [hext]; exact hwit),
    hdr, proof, hh, hp, hWB, hWO, fun U hU hev => ?_⟩
  refine huniq U ((inShardBall01_congr hs1 h3).mp hU) ?_
  rw [← hz]; exact hev

private theorem weak_tightE_bits_124_1_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 (fixedRootQueries starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_keyWith_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBoundE_bits_124_1 1 _ _ _ Q W (by decide) hN hSQ

private theorem weak_tightE_bits_124_1_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      ((Q + ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (Nat.zero_le _) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds 0 hS
  have h := tightBoundE_bits_124_1 1 0 _ _ Q W (by decide) hN hSQ
  simpa only [Nat.zero_add] using h

/-- Generic tight byte-level lift for binary one-shard extraction with generated keys under
`shapeOkWith qlog`. -/
theorem verifyBytesOfWith_oneShard_knowledge_bin_keyed_field_tight
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {θ : ℝ} {L : ℕ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hqnP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × BAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidUWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds T l (attempt out.1))
          (batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatchWith (qlog := qlog) P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOfWith (qlog := qlog) P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]; exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqnP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f a)
    (FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T)
    (fixedBatchSoundWith (qlog := qlog) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  have hstep : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) := by
    intro s l x
    have h := queryBound_simStep_load (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) (W := DigestWords.digestWords) .v6Batch
      (unpinnedGrammarFam binaryTail P k₀ sys)
      (unpinnedGrammarFam_parsesBytes binaryTail P k₀ sys) s₀ s x
    rwa [unpinnedGrammarFam_maxDigestsU, hshards1] at h
  have hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
        (sys.fri.numQueries + 1) 64) (((Digest × A) × Log ByteAns) × Bool) :=
    fun a => batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a)
      (fun p => attempt p.1)
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l a.1 a.2
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hstep hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E cont hcont
  have hsimQ := S.queryBound_adversaryLog_of_cost hstep attempt hM
  have hsimS := S.queryBoundOn_adversaryLog hsq hv.queryBound hadvK attempt
  have hideal' := hideal hf hsimQ hsimS (fun p => attempt p.1)
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
        (fun p => attempt p.1) := rfl
  rw [hexp] at hmain
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        E l (attempt out.1)) →
      out.2 = true ∧ E l (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hE⟩
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOfWith (qlog := qlog) P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    exact ⟨(byteExperiment_accepts hv _ _ hout G hG).trans hchk, hE⟩
  refine (prob_mono_of_outcome hred).trans (hmain.trans ?_)
  have hcontE : prob (fun out L'' =>
        (∃ f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
            (sys.fri.numQueries + 1) 64 x,
          (∀ x y, L''.dlookup x = some y → f x = y) ∧
          tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1.1) = true) ∧
        ∃ s l2 L, S.Inv out.1.2 s l2 ∧
          CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2 ∧
          KeysIn L l2 ∧
          ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) out.1.2 ∧
          ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
          FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T out.1.2 (attempt out.1.1) ∧
          VerifierAccepts (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) out.1.2
            (attempt out.1.1) ∧
          E out.1.2 (attempt out.1.1))
      (batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
        (fun p => attempt p.1)) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
              (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1.1) = true) ∧
            BatchCoveredPruned P.bounds.toBounds (attempt out.1.1).2 ∧
            ¬ GoodValidUWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds T l (attempt out.1.1))
        (batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
          (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
          (fun p => attempt p.1)) [] := by
    refine prob_mono (fun out L'' h => ?_) _ _
    obtain ⟨⟨f, hfL'', hfacc⟩, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, haccB, hvacc, hE⟩ := h
    have hcov : BatchCoveredPruned P.bounds.toBounds (attempt out.1.1).2 := by
      have hV := hvacc (fun x => (out.1.2.dlookup x).getD default) (fun x y hxy => by simp [hxy])
      simp only [fixedBatchCheckOfWith, Profile.batchCheckOfWith, Bool.and_eq_true] at hV
      exact Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hV.2.1).1
    refine ⟨⟨f, hfL'', hfacc⟩, hcov, fun hgood => hE ?_⟩
    obtain ⟨hnoHit, hall⟩ := hgood
    obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex, hW⟩ := hall f hfL'' hfacc
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y hxy =>
      hfL'' x y (dlookup_of_prefix hxy hpre)
    have hz := byteZeta_eq_zetaOfBatchTensorWith (qlog := qlog) (T := T) hma hNp (le_max_left _ _)
      s₀ hinv hco hb hb' haccB f hfL hp
    exact extractedFieldValidBytesU_of_goodValidWith hinv hco hkeys haccB hnoHit hpre hqn0 hh hp
      hhdr1 hpre' hst1 hz hex hW
  refine (add_le_add (hcontE.trans hideal') le_rfl).trans ?_
  exact le_rfl

/-- Generic tight byte-level lift for multi-arity one-shard extraction with generated keys under
`shapeOkWith qlog`. -/
theorem verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {θ : ℝ} {L : ℕ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqnP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × BAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidUMultiWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds T l (attempt out.1))
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatchWith (qlog := qlog) P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOfWith (qlog := qlog) P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]; exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqnP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes)
    (fun f a => tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a)
    (FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T)
    (fixedBatchSoundMWith (qlog := qlog) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  have hstep : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) := by
    intro s l x
    have h := queryBound_simStep_load (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) (W := DigestWords.digestWords) .v6Batch
      (unpinnedGrammarFam multiTail P k₀ sys)
      (unpinnedGrammarFam_parsesBytes multiTail P k₀ sys) s₀ s x
    rwa [unpinnedGrammarFam_maxDigestsU, hshards1] at h
  have hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
        (sys.fri.numQueries + 1) 64) (((Digest × A) × Log ByteAns) × Bool) :=
    fun a => batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
      (.pure a) (fun p => attempt p.1)
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l a.1 a.2
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hstep hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E cont hcont
  have hsimQ := S.queryBound_adversaryLog_of_cost hstep attempt hM
  have hsimS := S.queryBoundOn_adversaryLog hsq hv.queryBound hadvK attempt
  have hideal' := hideal hf hsimQ hsimS (fun p => attempt p.1)
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
        (fun p => attempt p.1) := rfl
  rw [hexp] at hmain
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        E l (attempt out.1)) →
      out.2 = true ∧ E l (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hE⟩
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOfWith (qlog := qlog) P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    exact ⟨(byteExperiment_accepts hv _ _ hout G hG).trans hchk, hE⟩
  refine (prob_mono_of_outcome hred).trans (hmain.trans ?_)
  have hcontE : prob (fun out L'' =>
        (∃ f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
            (sys.fri.numQueries + 1) 64 x,
          (∀ x y, L''.dlookup x = some y → f x = y) ∧
          tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1.1) = true) ∧
        ∃ s l2 L, S.Inv out.1.2 s l2 ∧
          CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2 ∧
          KeysIn L l2 ∧
          ¬ HybridBad (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes) out.1.2 ∧
          ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
          FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T out.1.2 (attempt out.1.1) ∧
          VerifierAccepts (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T) out.1.2
            (attempt out.1.1) ∧
          E out.1.2 (attempt out.1.1))
      (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
        (fun p => attempt p.1)) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
              (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              tensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f (attempt out.1.1) = true) ∧
            BatchCoveredPruned P.bounds.toBounds (attempt out.1.1).2 ∧
            ¬ GoodValidUMultiWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds T l (attempt out.1.1))
        (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
          (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
          (fun p => attempt p.1)) [] := by
    refine prob_mono (fun out L'' h => ?_) _ _
    obtain ⟨⟨f, hfL'', hfacc⟩, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, haccB, hvacc, hE⟩ := h
    have hcov : BatchCoveredPruned P.bounds.toBounds (attempt out.1.1).2 := by
      have hV := hvacc (fun x => (out.1.2.dlookup x).getD default) (fun x y hxy => by simp [hxy])
      simp only [fixedBatchCheckOfWith, Profile.batchCheckOfWith, Bool.and_eq_true] at hV
      exact Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hV.2.1).1
    refine ⟨⟨f, hfL'', hfacc⟩, hcov, fun hgood => hE ?_⟩
    obtain ⟨hnoHit, hall⟩ := hgood
    obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex, hW⟩ := hall f hfL'' hfacc
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y hxy =>
      hfL'' x y (dlookup_of_prefix hxy hpre)
    have hz := byteZeta_eq_zetaOfBatchTensorMultiWith (qlog := qlog) (T := T) hma hNp
      (le_max_left _ _) s₀ hinv hco hb hb' haccB f hfL hp
    exact extractedFieldValidBytesU_of_goodValidWith hinv hco hkeys haccB hnoHit hpre hqn0 hh hp
      hhdr1 hpre' hst1 hz hex hW
  refine (add_le_add (hcontE.trans hideal') le_rfl).trans ?_
  exact le_rfl

/-- Generic tight byte-level lift for binary one-shard extraction without fixed traces under
`shapeOkWith qlog`. -/
theorem verifyBytesOfWith_oneShard_knowledge_bin_noFixed_field_tight
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = false) (hqnP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidUSysWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds (emptyTrace sys) l
                  (attempt out.1))
          (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
              (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith qlog k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatchWith (qlog := qlog) P k sys
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => hf ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ :=
        Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
      rw [hdec] at hk'; cases hk'; rw [hks] at hs'; cases hs'; exact hf'
    rw [prob_false]; exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqnP
  let attempt : A → Batch := fun a => batchOf (output a).2.2
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k)) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      ((hload (encodeKey k)).add ((hadv (encodeKey k)).queryCost (fun _ => le_rfl))) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammar P k sys) s₀
    (prefixDigest (unpinnedGrammar P k sys).initBytes)
    (fun f b => batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f b)
    (StrictAcceptsBatchWith qlog P k sys)
    (fixedKeySoundWith (qlog := qlog) hma hNp (le_max_left _ _) le_rfl s₀)
  have hstep : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) := by
    intro s l x
    have h := queryBound_simStep_load (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) (W := DigestWords.digestWords) .v6Batch
      (unpinnedGrammar P k sys)
      (unpinnedGrammarWith_parsesBytes binaryTail P k sys) s₀ s x
    show (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9)
    have hmd : (unpinnedGrammar P k sys).maxDigests = 2 := by
      show P.bounds.shards + 1 = 2; omega
    rwa [hmd] at h
  have hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
        (sys.fri.numQueries + 1) 64) ((A × Log ByteAns) × Bool) :=
    fun a => batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds (.pure a)
      (fun p => attempt p.1)
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  let E : Log ByteAns → Batch → Prop := fun l b =>
    ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l b
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hstep hv hfaith
    (adv (encodeKey k)) (hadv (encodeKey k)) attempt hM E cont hcont
  have hsimQ := S.queryBound_adversaryLog_of_cost hstep attempt hM
  have hsimS := S.queryBoundOn_adversaryLog hsq hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hsimQ hsimS (fun p => attempt p.1)
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1) := rfl
  rw [hexp] at hmain
  have hred : ∀ out l, Outcome (byteExperiment verifyM (adv (encodeKey k)) attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
          (output out.1).2.2 = true) ∧
        E l (attempt out.1)) →
      out.2 = true ∧ E l (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hE⟩
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
    rw [hdec] at hk'; cases hk'; rw [hks] at hs'; cases hs'
    have hbo : attempt out.1 = b := by simp [attempt, batchOf, hb]
    exact ⟨(byteExperiment_accepts hv _ _ hout G hG).trans (by rwa [hbo]), hE⟩
  refine (prob_mono_of_outcome hred).trans (hmain.trans ?_)
  have hcontE : prob (fun out L'' =>
        (∃ f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
            (sys.fri.numQueries + 1) 64 x,
          (∀ x y, L''.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1.1) = true) ∧
        ∃ s l2 L, S.Inv out.1.2 s l2 ∧
          CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2 ∧
          KeysIn L l2 ∧
          ¬ HybridBad (prefixDigest (unpinnedGrammar P k sys).initBytes) out.1.2 ∧
          ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
          StrictAcceptsBatchWith qlog P k sys out.1.2 (attempt out.1.1) ∧
          VerifierAccepts (fun G b => P.batchCheckOfWith qlog k sys G b) out.1.2
            (attempt out.1.1) ∧
          E out.1.2 (attempt out.1.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1)) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
              (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f (attempt out.1.1) = true) ∧
            BatchCoveredPruned P.bounds.toBounds (attempt out.1.1) ∧
            ¬ GoodValidUSysWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds (emptyTrace sys) l
                (attempt out.1.1))
        (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
          (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1)) [] := by
    refine prob_mono (fun out L'' h => ?_) _ _
    obtain ⟨⟨f, hfL'', hfacc⟩, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, haccB, hvacc, hE⟩ := h
    have hcov : BatchCoveredPruned P.bounds.toBounds (attempt out.1.1) := by
      have hV := hvacc (fun x => (out.1.2.dlookup x).getD default) (fun x y hxy => by simp [hxy])
      simp only [Profile.batchCheckOfWith, Bool.and_eq_true] at hV
      exact Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hV.1).1
    refine ⟨⟨f, hfL'', hfacc⟩, hcov, fun hgood => hE ?_⟩
    obtain ⟨hnoHit, hall⟩ := hgood
    obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex, hW⟩ := hall f hfL'' hfacc
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y hxy =>
      hfL'' x y (dlookup_of_prefix hxy hpre)
    have hz := byteZetaK_eq_zetaOfBatchTensorWith (qlog := qlog) hma hNp (le_max_left _ _) s₀
      hinv hco hb hb' haccB f hfL hp
    exact extractedFieldValidBytesK_of_goodValidWith hinv hco hkeys haccB hnoHit hpre hqn0 hh hp
      hhdr1 hpre' hst1 hz hex hW
  refine (add_le_add (hcontE.trans hideal') le_rfl).trans ?_
  exact le_of_eq (by
    unfold tightBoundE tightQueries
    simp only [Nat.zero_add, Nat.add_zero]
    rfl)

/-- Generic tight byte-level lift for multi-arity one-shard extraction without fixed traces under
`shapeOkWith qlog`. -/
theorem verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hcapP : 0 < P.fri.maxLogArity) (hqnP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f
                  (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidUSysMultiWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds (emptyTrace sys) l
                  (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
              (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith qlog k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatchWith (qlog := qlog) P k sys
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => hf ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ :=
        Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
      rw [hdec] at hk'; cases hk'; rw [hks] at hs'; cases hs'; exact hf'
    rw [prob_false]; exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqnP
  let attempt : A → Batch := fun a => batchOf (output a).2.2
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k)) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      ((hload (encodeKey k)).add ((hadv (encodeKey k)).queryCost (fun _ => le_rfl))) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarM P k sys) s₀
    (prefixDigest (unpinnedGrammarM P k sys).initBytes)
    (fun f b => batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f b)
    (StrictAcceptsBatchWith qlog P k sys)
    (fixedKeySoundMWith (qlog := qlog) hma hNp (le_max_left _ _) le_rfl s₀)
  have hstep : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) := by
    intro s l x
    have h := queryBound_simStep_load (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) (W := DigestWords.digestWords) .v6Batch
      (unpinnedGrammarM P k sys)
      (unpinnedGrammarWith_parsesBytes multiTail P k sys) s₀ s x
    show (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9)
    have hmd : (unpinnedGrammarM P k sys).maxDigests = 2 := by
      show P.bounds.shards + 1 = 2; omega
    rwa [hmd] at h
  have hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
        (sys.fri.numQueries + 1) 64) ((A × Log ByteAns) × Bool) :=
    fun a => batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
      P.bounds.toBounds (.pure a) (fun p => attempt p.1)
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  let E : Log ByteAns → Batch → Prop := fun l b =>
    ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l b
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hstep hv hfaith
    (adv (encodeKey k)) (hadv (encodeKey k)) attempt hM E cont hcont
  have hsimQ := S.queryBound_adversaryLog_of_cost hstep attempt hM
  have hsimS := S.queryBoundOn_adversaryLog hsq hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hsimQ hsimS (fun p => attempt p.1)
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1) := rfl
  rw [hexp] at hmain
  have hred : ∀ out l, Outcome (byteExperiment verifyM (adv (encodeKey k)) attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOfWith qlog G (encodeKey k) (output out.1).1 (output out.1).2.1
          (output out.1).2.2 = true) ∧
        E l (attempt out.1)) →
      out.2 = true ∧ E l (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hE⟩
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
    rw [hdec] at hk'; cases hk'; rw [hks] at hs'; cases hs'
    have hbo : attempt out.1 = b := by simp [attempt, batchOf, hb]
    exact ⟨(byteExperiment_accepts hv _ _ hout G hG).trans (by rwa [hbo]), hE⟩
  refine (prob_mono_of_outcome hred).trans (hmain.trans ?_)
  have hcontE : prob (fun out L'' =>
        (∃ f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
            (sys.fri.numQueries + 1) 64 x,
          (∀ x y, L''.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f
            (attempt out.1.1) = true) ∧
        ∃ s l2 L, S.Inv out.1.2 s l2 ∧
          CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2 ∧
          KeysIn L l2 ∧
          ¬ HybridBad (prefixDigest (unpinnedGrammarM P k sys).initBytes) out.1.2 ∧
          ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
          StrictAcceptsBatchWith qlog P k sys out.1.2 (attempt out.1.1) ∧
          VerifierAccepts (fun G b => P.batchCheckOfWith qlog k sys G b) out.1.2
            (attempt out.1.1) ∧
          E out.1.2 (attempt out.1.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1)) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
              (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f
                (attempt out.1.1) = true) ∧
            BatchCoveredPruned P.bounds.toBounds (attempt out.1.1) ∧
            ¬ GoodValidUSysMultiWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds (emptyTrace sys) l
                (attempt out.1.1))
        (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
          P.bounds.toBounds (S.adversaryLog verifyM (adv (encodeKey k)) attempt)
          (fun p => attempt p.1)) [] := by
    refine prob_mono (fun out L'' h => ?_) _ _
    obtain ⟨⟨f, hfL'', hfacc⟩, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, haccB, hvacc, hE⟩ := h
    have hcov : BatchCoveredPruned P.bounds.toBounds (attempt out.1.1) := by
      have hV := hvacc (fun x => (out.1.2.dlookup x).getD default) (fun x y hxy => by simp [hxy])
      simp only [Profile.batchCheckOfWith, Bool.and_eq_true] at hV
      exact Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hV.1).1
    refine ⟨⟨f, hfL'', hfacc⟩, hcov, fun hgood => hE ?_⟩
    obtain ⟨hnoHit, hall⟩ := hgood
    obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex, hW⟩ := hall f hfL'' hfacc
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y hxy =>
      hfL'' x y (dlookup_of_prefix hxy hpre)
    have hz := byteZetaK_eq_zetaOfBatchTensorMultiWith (qlog := qlog) hma hNp (le_max_left _ _) s₀
      hinv hco hb hb' haccB f hfL hp
    exact extractedFieldValidBytesK_of_goodValidWith hinv hco hkeys haccB hnoHit hpre hqn0 hh hp
      hhdr1 hpre' hst1 hz hex hW
  refine (add_le_add (hcontE.trans hideal') le_rfl).trans ?_
  exact le_of_eq (by
    unfold tightBoundE tightQueries
    simp only [Nat.zero_add, Nat.add_zero]
    rfl)

private theorem extractedValidBytesU_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {d : Digest} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hshards1 : P.bounds.shards = 1)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hacc : P.verifyBytesOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (hv : ExtractedFieldValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes)) :
    ExtractedValidBytesU k₀ sys T P.bounds θ l d (batchOf proofBytes) := by
  obtain ⟨hdr, -, hh, -, -, -, -⟩ := hv.2
  obtain ⟨-, hhdr, -, -⟩ := oneShard_of_verifyBytesOfWith (hdec d) (hsys d) hshards1 hacc hh
  obtain ⟨-, key', sys', expected, msgs, b, hk', hs', -, -, -, hb, -, hchk, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesOf_batchCheckWith (qlog := qlog) hacc
  rw [hdec d] at hk'; cases hk'
  rw [hsys d] at hs'; cases hs'
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  have hpre' : PreOk (sys.withFixedCommit d) P.bounds.toBounds (batchOf proofBytes).preamble := by
    rw [hbo]; exact preOk_of_batchCheckOfWith hchk
  have hpre : PreOk sys P.bounds.toBounds (batchOf proofBytes).preamble :=
    ⟨hpre'.shards, fun h hm => ⟨(hpre'.header h hm).active, (hpre'.header h hm).logDegrees,
      (hpre'.header h hm).logDegree_le, (hpre'.header h hm).claims,
      (hpre'.header h hm).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have hst : Model.statementOk sys (Model.preambleClaims (batchOf proofBytes).preamble)
      (batchOf proofBytes).preamble.messages = true := by
    have h := Profile.statementAdmitted_spec hadmit hstmt
    rw [statementOk_withFixedCommit, ← hcl, ← hml, batchClaims_eq] at h
    rw [hbo]; exact h
  obtain ⟨hdeg, hfix, hcons, -, hbal⟩ := hv.1
  have := fp3Model_charP
  exact ⟨statementWitness_of_fieldWitness hpre hhdr ⟨hdeg, hfix, hcons, hbal⟩ hkey hst, hv.2⟩

end CoreWith

/-! ## Binary preset (`v6_569`) for `Profile.verifyBytesWeak` -/

section WeakBinary

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at the binary preset (`logBlowup 2`) for
generated keys, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_bin_keyed_field_tight (qlog := fun _ => 0) (θ := 569 / 1024)
      hw hck hks hshards1 hma (by omega) hnum s₀ (fun hf _ _ _ _ hadv hadvS attempt =>
        knowledge_tensorFixed_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys (569 / 1024)
          P.bounds.toBounds T hplain Fp3Model.two_ne_zero hfixed hheightOk
          (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
          hshards1 hN (Fp3Model.natCast_inj_le hNp) (by rw [hf, hbl]; omega) (by norm_num)
          (by norm_num) (by rw [hf, hbl]; norm_num) (L := 5) (by rw [hf, hbl]; norm_num)
          (by positivity) (le_max_right _ _) le_rfl (by rw [hf]; exact hcpow)
          (by rw [hf, hqpow]; decide) (by decide)
          (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) (hf ▸ hbl)
            (hf ▸ hqn) (hf ▸ hqpow)
            (by show sys.maxLogDegree + 2 ≤ 31; rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide) v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 5 hB hG hC hZ
            (sepBound_of_le (m := 30) (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
              (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (binary, generated keys, field
balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_tight hw hck hks hT hshards1
      hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at the binary preset (`logBlowup 2`) for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_bin_keyed_field_tight (qlog := fun _ => 0) (θ := 569 / 1024)
      hw hck hks hshards1 hma (by omega) hnum s₀ (fun hf _ _ _ _ hadv hadvS attempt =>
        knowledge_tensorFixed_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys (569 / 1024)
          P.bounds.toBounds T hplain Fp3Model.two_ne_zero hfixed hheightOk
          (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
          hshards1 hN (Fp3Model.natCast_inj_le hNp) (by rw [hf, hbl]; omega) (by norm_num)
          (by norm_num) (by rw [hf, hbl]; norm_num) (L := 5) (by rw [hf, hbl]; norm_num)
          (by positivity) (le_max_right _ _) le_rfl (by rw [hf]; exact hcpow)
          (by rw [hf, hqpow]; decide) (by decide)
          (fun d v hs => rbrSound_pcsTensorJointJ_v6_569 (sys.withFixedCommit d) (hf ▸ hbl)
            (hf ▸ hqn) (hf ▸ hqpow)
            (by show sys.maxLogDegree + 2 ≤ 31; rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide) v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 5 hB hG hC hZ
            (sepBound_of_le (m := 30) (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
              (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_validWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 (extractedValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1
          hkey hstmt hG.2 hv'))⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (binary, generated keys, integer
balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_tight hw hck hks hT hshards1
      hma hbl hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at the binary preset (`logBlowup 2`) for
keys without fixed traces, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_bin_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 569 / 1024) hw hck hks hshards1 hma (by omega) hnum s₀ (fun hf _ _ _ _ hadv hadvS attempt =>
        knowledge_tensorSys_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys (569 / 1024)
          P.bounds.toBounds (emptyTrace sys) hplain Fp3Model.two_ne_zero hfixed hheightOk
          (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
          hshards1 hN (Fp3Model.natCast_inj_le hNp) (by rw [hf, hbl]; omega) (by norm_num)
          (by norm_num) (by rw [hf, hbl]; norm_num) (L := 5) (by rw [hf, hbl]; norm_num)
          (by positivity) (le_max_right _ _) le_rfl (by rw [hf]; exact hcpow)
          (by rw [hf, hqpow]; decide) (by decide)
          (fun v hs => rbrSound_pcsTensorJointJ_v6_569 sys (hf ▸ hbl) (hf ▸ hqn) (hf ▸ hqpow)
            (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide) v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 5 hB hG hC hZ
            (sepBound_of_le (m := 30) (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
              (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (binary, no fixed traces, field
balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at the binary preset (`logBlowup 2`) for
keys without fixed traces, over the base field, with integer balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_bin_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 569 / 1024) hw hck hks hshards1 hma (by omega) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        knowledge_tensorSys_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys (569 / 1024)
          P.bounds.toBounds (emptyTrace sys) hplain Fp3Model.two_ne_zero hfixed hheightOk
          (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
          hshards1 hN (Fp3Model.natCast_inj_le hNp) (by rw [hf, hbl]; omega) (by norm_num)
          (by norm_num) (by rw [hf, hbl]; norm_num) (L := 5) (by rw [hf, hbl]; norm_num)
          (by positivity) (le_max_right _ _) le_rfl (by rw [hf]; exact hcpow)
          (by rw [hf, hqpow]; decide) (by decide)
          (fun v hs => rbrSound_pcsTensorJointJ_v6_569 sys (hf ▸ hbl) (hf ▸ hqn) (hf ▸ hqpow)
            (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide) v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 5 hB hG hC hZ
            (sepBound_of_le (m := 30) (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
              (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 569 / 1024 * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (binary, no fixed traces, integer
balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

end WeakBinary

/-! ## EP1 presets (`compact400KBBalanced`, `ultraCompact400KBZk`, `compact400KBFast`) for `Profile.verifyBytesWeak` -/

section WeakEp1

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBBalanced` for
generated keys, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_tight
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by
    unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight (qlog := fun _ => 0)
      (θ := 77 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorFixedMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBBalanced`,
generated keys, field balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBBalanced` for
keys without fixed traces, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 77 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorSysMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBBalanced`,
no fixed traces, field balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.ultraCompact400KBZk` for
generated keys, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_tight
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight (qlog := fun _ => 0)
      (θ := 37 / 128) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorFixedMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk
            (sys.withFixedCommit d) hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`ultraCompact400KBZk`,
generated keys, field balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBFast` for
generated keys, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_tight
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight (qlog := fun _ => 0)
      (θ := 79 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorFixedMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBFast`,
generated keys, field balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBBalanced` for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_tight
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight (qlog := fun _ => 0)
      (θ := 77 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorFixedMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_validWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 (extractedValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1
          hkey hstmt hG.2 hv'))⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBBalanced`,
generated keys, integer balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBBalanced` for
keys without fixed traces, over the base field, with integer balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_base_tight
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
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 77 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorSysMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBBalanced`,
no fixed traces, integer balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.ultraCompact400KBZk` for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_tight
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight (qlog := fun _ => 0)
      (θ := 37 / 128) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorFixedMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk
            (sys.withFixedCommit d) hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_validWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 (extractedValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1
          hkey hstmt hG.2 hv'))⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`ultraCompact400KBZk`,
generated keys, integer balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.ultraCompact400KBZk` for
keys without fixed traces, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 37 / 128) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorSysMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`ultraCompact400KBZk`,
no fixed traces, field balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.ultraCompact400KBZk` for
keys without fixed traces, over the base field, with integer balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_base_tight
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
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 37 / 128) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorSysMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide)) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`ultraCompact400KBZk`,
no fixed traces, integer balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBFast` for
generated keys, over the base field, with integer balance and stage-1 uniqueness, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_tight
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_keyed_field_tight (qlog := fun _ => 0)
      (θ := 79 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorFixedMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesU_of_validWith (qlog := fun _ => 0) hdec hsys hshards1 hθ
        hplainC hT hG.2 (extractedValidBytesU_of_fieldWith (qlog := fun _ => 0) hdec hsys hshards1
          hkey hstmt hG.2 hv'))⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBFast`,
generated keys, integer balance, stage-1 uniqueness, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBFast` for
keys without fixed traces, over the base field, with field balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 79 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorSysMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBFast`,
no fixed traces, field balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-- **Knowledge soundness of `Profile.verifyBytesWeak` at `FriParams.compact400KBFast` for
keys without fixed traces, over the base field, with integer balance, tight bound.** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_base_tight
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
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesOfWith_oneShard_knowledge_multi_noFixed_field_tight (qlog := fun _ => 0)
      (θ := 79 / 256) hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_tensorSysMulti_all_sqWith (qlog := fun _ => 0) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) hshards1 hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidBytesK_of_fieldWith (qlog := fun _ => 0) hdec hks hshards1 hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-- **124.1-bit knowledge soundness of `Profile.verifyBytesWeak` (`compact400KBFast`,
no fixed traces, integer balance, base-field tables).** -/
theorem verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOfWith (fun _ => 0) k sys G b) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (weak_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

end WeakEp1

end Cryptix.CertiFRI.P3.VerifyBytesWeakExtract
