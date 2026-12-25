import CryptixProofs.CertiFRI.P3.UnpinnedWalkChain
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The binary batch verifier under the log-strict and the ideal challenger

`unpinned_walk`: if the rounds of the byte-level log `l` carry the challenges of the field-level
oracle `f` for the grammar `unpinnedGrammar P key sys` (`ChainCoupling.CouplingFacts`), then the
binary batch verifier `Stark.verifyBatchTensor` that accepts with the log-strict challenger
`strictLog .v6Batch l` from the initial state of the key accepts with the ideal challenger
`uChallengerTensor (spongeToFS s₀ f)`, for any Merkle hashers, on every batch that passes the
profile's preamble checks.

The walk is that of the pinned verifier (`P3/PinnedWalk.lean`) without the round of `z₀`: the
rounds `0` and `1` (`β`, `γ`, `prefixU_joint`) are shared by all shards, and every shard continues
from the state after `γ` (`shardU_joint`: `α`, `ζ` from `PinnedWalk.mainChallenges_joint`, and
the opening proof from `PinnedWalk.verifyClaimsFromTensor_joint`). The verdict reads the
challengers only through these values (`verifyBatchTensor_of_joint`).

`batchTranscriptSimulation`: the transcript simulator of the binary batch check
`Profile.batchCheckOf` (`BatchTranscriptSimulation`), with at most `S + 11` coordinate queries
per byte-level query, `S` the profile's bound on the number of shards.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open ByteTranscript PinnedWalk

/-! ## Facts of an accepted shard -/

section Facts

theorem mem_claimValues' {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    {c : CommitmentOpening GoldilocksExt3 Digest} {m : MatrixOpening GoldilocksExt3}
    {po : PointOpening GoldilocksExt3} {x : GoldilocksExt3}
    (hc : c ∈ claims.toList) (hm : m ∈ c.matrices.toList) (hpo : po ∈ m.points.toList)
    (hx : x ∈ po.values.toList) : x ∈ (claimValues claims).toList := by
  simp only [claimValues, List.mem_flatMap]
  exact ⟨c, hc, m, hm, po, hpo, hx⟩

theorem exists_value_matrixOpening' (k : ℕ) (ζ : GoldilocksExt3)
    {rows : Array (Array GoldilocksExt3)} {w : ℕ}
    (hw : 0 < w) (h : rowsOk rows 1 w = true) :
    ∃ po ∈ (matrixOpening k [ζ] rows).points.toList, ∃ x, x ∈ po.values.toList := by
  obtain ⟨rs⟩ := rows
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨hsize, hall⟩ := h
  cases rs with
  | nil => cases hsize
  | cons r rs =>
    have hr : r.size = w := hall r (Array.mem_toList_iff.mp List.mem_cons_self)
    exact ⟨⟨ζ, r⟩, List.mem_cons_self, r[0]'(by omega), Array.getElem_mem_toList _⟩

/-- `claimValues_openingClaims_ne_nil'`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem claimValues_openingClaims_ne_nil'With {qlog : Stark.Circuit Goldilocks → ℕ} {IP CP : Type} (sys : System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (hshape : Stark.shapeOkWith qlog sys proof = true) (ζ : GoldilocksExt3) :
    (claimValues (openingClaims sys proof ζ)).toList ≠ [] := by
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hne⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hshape
  cases hact : activeIndices proof.active with
  | nil =>
    rw [hact] at hne
    cases hne
  | cons ci rest =>
    have hp : (ci, 0) ∈ (activeIndices proof.active).zipIdx := by
      rw [hact, List.zipIdx_cons]
      exact List.mem_cons_self
    obtain ⟨-, hq⟩ := hall (ci, 0) hp
    obtain ⟨po, hpo, x, hx⟩ := exists_value_matrixOpening' (proof.logDegrees.getD 0 0) ζ
      (Nat.mul_pos (Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _))
        (by decide : 0 < ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))) hq
    refine List.ne_nil_of_mem (mem_claimValues'
      (c := ⟨proof.quotientCommit, ((activeIndices proof.active).zipIdx.map fun p : ℕ × ℕ =>
        matrixOpening (proof.logDegrees.getD p.2 0) [ζ]
          (proof.quotientOpened.getD p.2 #[])).toArray⟩) ?_ ?_ hpo hx)
    · simp only [openingClaims, Array.toList_append]
      exact List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_map.mpr ⟨(ci, 0), hp, rfl⟩

/-- The opened values of a proof that passes the shape check are not empty: the quotient of its
first active circuit is opened in a row of `quotientDegree · 3` values. -/
theorem claimValues_openingClaims_ne_nil' {IP CP : Type} (sys : System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (hshape : Stark.shapeOk sys proof = true) (ζ : GoldilocksExt3) :
    (claimValues (openingClaims sys proof ζ)).toList ≠ [] :=
  claimValues_openingClaims_ne_nil'With (qlog := Stark.quotientLog) (sys := sys) (proof := proof) (hshape := hshape) (ζ := ζ)

/-- `finalPoly_ne_of_shardOkTensor`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem finalPoly_ne_of_shardOkTensorWith {qlog : Stark.Circuit Goldilocks → ℕ} {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkTensorWith qlog iM fM C sys s β γ k hdr proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold shardOkTensorWith checkAfterChallengesTensor at h
  simp only [Bool.and_eq_true, verifyClaimsFromTensor, verifyFromTensor] at h
  have hsh := h.2.2.1.2.2.1
  simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at hsh
  rw [hsh.1.1.2]
  exact (Nat.two_pow_pos _).ne'

theorem finalPoly_ne_of_shardOkTensor {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkTensor iM fM C sys s β γ k hdr proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 :=
  finalPoly_ne_of_shardOkTensorWith (qlog := Stark.quotientLog) (h := h)

end Facts

/-! ## The shared rounds -/

section Prefix

variable {sep : DomainSep} {l : Log ByteAns} {G : Grammar} {ms : ℕ → RawMsg}
  {fslots slots : ℕ} (s₀ : Digest) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

/-- **`β` and `γ`.** -/
theorem prefixU_joint (hc : CouplingFacts sep l G s₀ f) (hfslots : 0 < fslots)
    (h0 : RoundOK G ms 0) (h1 : RoundOK G ms 1)
    (hs0 : G.sched (histOf ms 1) = [true]) (hs1 : G.sched (histOf ms 2) = [true])
    {β γ : GoldilocksExt3} {sγ : ChallengerState}
    (hlc : lookupChallenges (strictLog sep l)
      ((strictLog sep l).observeAll (some (absorbing G.initBytes)) (ms 0)) = (β, γ, some sγ))
    (hm1 : ms 1 = [.ext β]) :
    (lookupChallenges (idealChal s₀ f)
        ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).1 = β ∧
      (lookupChallenges (idealChal s₀ f)
        ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).2.1 = γ ∧
      RA sep l G ms 2 [.ext γ] sγ (lookupChallenges (idealChal s₀ f)
        ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).2.2 := by
  have hNA := noneAbsorbing_strictLog sep l
  have hA0 := (RA.init (sep := sep) (l := l) G ms).observeAll s₀ f (ms 0)
  rw [List.nil_append] at hA0
  have hS0 := hA0.start h0
  rw [strictLog_observeAll_some] at hlc
  simp only [lookupChallenges] at hlc ⊢
  cases hb : ((strictLog sep l).sampleExt
      (some ((ms 0).foldl ChallengerState.observe3 (absorbing G.initBytes)))).2 with
  | none =>
    rw [hb, hNA.observe_none, hNA.sampleExt_none] at hlc
    obtain ⟨-, -, h⟩ := hlc
  | some sβ =>
    obtain ⟨hvb, hSb⟩ := hS0.sampleExt s₀ f hc (by rw [hs0]; rfl) hfslots hb
    rw [hb] at hlc
    simp only [Prod.mk.injEq] at hlc
    obtain ⟨hβ, hlc⟩ := hlc
    have hA1 := hSb.close s₀ f hs0.symm (by simp)
      (.ext ((strictLog sep l).sampleExt
        (some ((ms 0).foldl ChallengerState.observe3 (absorbing G.initBytes)))).1)
    rw [hβ, ← hm1] at hA1
    have hS1 := hA1.start h1
    have hobs : (strictLog sep l).observe (some sβ) (.ext β) = some (sβ.observe3 (.ext β)) := rfl
    rw [hβ, hobs] at hlc
    cases hg : ((strictLog sep l).sampleExt (some (sβ.observe3 (.ext β)))).2 with
    | none =>
      rw [hg, hNA.observe_none] at hlc
      obtain ⟨-, h⟩ := hlc
      cases h
    | some sg =>
      have hvbI := hvb
      rw [hβ] at hvbI
      have hS1' : RS sep l G ms 1 [] (sβ.observe3 (.ext β))
          ((idealChal s₀ f).observe ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll
            UStateTensor.init (ms 0))).2
            (.ext ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init
              (ms 0))).1)) := by
        rw [← hvbI]
        exact hS1
      obtain ⟨hvg, hSg⟩ := hS1'.sampleExt s₀ f hc (by rw [hs1]; rfl) hfslots hg
      rw [hg] at hlc
      obtain ⟨hγ, hsγ⟩ := hlc
      have hobs2 : (strictLog sep l).observe (some sg) (.ext γ) = some (sg.observe3 (.ext γ)) :=
        rfl
      rw [hγ, hobs2, Option.some.injEq] at hsγ
      rw [hγ] at hvg
      refine ⟨hvbI.symm, hvg.symm, ?_⟩
      have hA2 := hSg.close s₀ f hs1.symm (by simp) (.ext γ)
      rw [hsγ] at hA2
      rw [← hvg]
      exact hA2

end Prefix

/-! ## A shard -/

section Shard

variable {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

/-- `shardU_joint`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shardU_jointWith {qlog : Stark.Circuit Goldilocks → ℕ} (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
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
    shardOkTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂) (idealChal s₀ f) sys t β γ k hdr proof =
      true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  have hfne := (finalPoly_ne_of_shardOkTensorWith (qlog := qlog)) h
  unfold shardOkTensorWith at h ⊢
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
  cases hst : (mainChallenges (strictLog .v6Batch l) (some s3) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesTensor_of_none _ _ sys proof _ β γ acc hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta with hζ
  set claims := openingClaims sys proof ζ with hclaims
  set ms := shardChainU (batchFirstMessage sys pre) β γ k proof claims sys.fri with hms
  have hshapeC : claimShape claims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [hclaims, claimShape_openingClaimsWith sys proof hshape ζ, hact', hlog']
  have hok := roundOKU_chain hN hNp key hpre (β := β) (γ := γ) hk proof hh hshapeC
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape ζ) hfne
  have hsch := schedU_chain (T := binaryTail) hN hNp key hpre (ms := ms) rfl hk rfl hh hshapeC
  have hA' : RA .v6Batch l (unpinnedGrammar P key sys) ms 2 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | j
    · exact h0
    · exact h1
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  unfold checkAfterChallengesTensor at hcheck ⊢
  simp only [Bool.and_eq_true] at hcheck ⊢
  rw [hst] at hcheck
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨hz, htc⟩, hvc⟩, hco⟩ := hcheck
  refine ⟨⟨⟨hz, htc⟩, ?_⟩, hco⟩
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hR : ∀ r, 3 + 1 + r + 1 = r + 5 := fun r => by omega
  refine verifyClaimsFromTensor_joint s₀ f hc hf0 hs0 _ _ sys.fri claims proof.openingProof
    (j := 3) (by rw [hsch 3]; exact hS4) (by rw [hsch 3]; exact List.cons_ne_nil _ _) rfl
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof hshape ζ)
    (hsch 4) (hok 4 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC, hact', hlog']
      exact pos_tensorChallenges_starkShape sys _ hact_ne proof.logDegrees)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChainU, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 5)]
    simp only [schedAtU, binaryTail, schedAt, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 5) (by omega)
  · rw [hR]
    simp only [hms, shardChainU, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAtU, binaryTail, schedAt, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

/-- **A shard**: from the states related after `γ`, the check of the shard that accepts with the
log-strict challenger accepts with the ideal challenger. -/
theorem shardU_joint (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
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
    shardOkTensor (prunedMmcs H₁) (prunedMmcs H₂) (idealChal s₀ f) sys t β γ k hdr proof =
      true :=
  shardU_jointWith (qlog := Stark.quotientLog) (hc := hc) (hN := hN) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (hpre := hpre) (hk := hk) (hh := hh) (H₁ := H₁) (H₂ := H₂) (proof := proof) (h0 := h0) (h1 := h1) (hA := hA) (h := h)

end Shard

/-! ## The verdict -/

section Verdict

variable {σ σ' : Type}

/-- `β`, `γ` and the state after them. -/
def lcOfU (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest) :
    GoldilocksExt3 × GoldilocksExt3 × σ :=
  lookupChallenges C (C.observeAll init (batchFirstMessage sys pre))

/-- `verifyBatchTensor_of_joint`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchTensor_of_jointWith {qlog : Stark.Circuit Goldilocks → ℕ} (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfU C' init' sys b.preamble).1 = (lcOfU C init sys b.preamble).1)
    (hg : (lcOfU C' init' sys b.preamble).2.1 = (lcOfU C init sys b.preamble).2.1)
    (hsh : ∀ x ∈ (b.preamble.headers.toList.zip b.proofs.toList).zipIdx,
      shardOkTensorWith qlog iM fM C sys (lcOfU C init sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true →
        shardOkTensorWith qlog iM fM C' sys (lcOfU C' init' sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true)
    (h : verifyBatchTensorWith qlog iM fM C init sys b = true) :
    verifyBatchTensorWith qlog iM fM C' init' sys b = true := by
  have e : ∀ {τ : Type} (D : Challenger τ Goldilocks GoldilocksExt3 Digest) (i : τ),
      verifyBatchTensorWith qlog iM fM D i sys b =
        ((b.preamble.headers.size != 0 && b.preamble.headers.size == b.proofs.size)
          && ((messagesAccumulator (lcOfU D i sys b.preamble).1 (lcOfU D i sys b.preamble).2.1
                (b.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (b.preamble.headers.toList.zip b.proofs.toList).zipIdx.all
              (fun x => shardOkTensorWith qlog iM fM D sys (lcOfU D i sys b.preamble).2.2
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

/-- **The verdict reads the challenger through `β`, `γ` and the shards.** -/
theorem verifyBatchTensor_of_joint (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hb : (lcOfU C' init' sys b.preamble).1 = (lcOfU C init sys b.preamble).1)
    (hg : (lcOfU C' init' sys b.preamble).2.1 = (lcOfU C init sys b.preamble).2.1)
    (hsh : ∀ x ∈ (b.preamble.headers.toList.zip b.proofs.toList).zipIdx,
      shardOkTensor iM fM C sys (lcOfU C init sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true →
        shardOkTensor iM fM C' sys (lcOfU C' init' sys b.preamble).2.2
          (lcOfU C init sys b.preamble).1 (lcOfU C init sys b.preamble).2.1
          x.2 x.1.1 x.1.2 = true)
    (h : verifyBatchTensor iM fM C init sys b = true) :
    verifyBatchTensor iM fM C' init' sys b = true :=
  verifyBatchTensor_of_jointWith (qlog := Stark.quotientLog) (iM := iM) (fM := fM) (C := C) (C' := C') (init := init) (init' := init') (sys := sys) (b := b) (hb := hb) (hg := hg) (hsh := hsh) (h := h)

end Verdict

/-! ## The walk -/

section Walk

theorem boundsLE_boundsMax (sys : System Goldilocks Digest) (B : BatchBounds) :
    BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := by
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  exact ⟨hc, hl, hs, hcl, hm, hlen⟩

/-- `unpinned_walk`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem unpinned_walkWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys b = true) :
    verifyBatchTensorWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys b = true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hN := boundsLE_boundsMax sys P.bounds
  obtain ⟨hshards, hhdr, hmsgs, hmlen⟩ :=
    Admissible.batchCoveredOk_spec (Profile.preambleOk_spec hpreOk).1
  set pre := b.preamble with hpre_def
  set m0 : RawMsg := batchFirstMessage sys pre
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchTensor_of_lookup_noneWith (qlog := qlog) (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys b (by rw [hlc])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfU (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (β, γ, some sγ) :=
    hlc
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
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk)
      (Array.getElem?_eq_getElem (by omega)))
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
    exact (headerOk_ofWith (qlog := qlog)) hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  -- the shared rounds, read along the chain of shard `0`
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  set proof0 := b.proofs[0]'(by omega)
  set claims0 := openingClaims sys proof0 0
  have hshape0 : claimShape claims0 = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [claimShape_openingClaimsWith sys proof0 hsh0 0, ha0, hl0]
  have hok0 := roundOKU_chain hN hNp key hPre (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    ((claimValues_openingClaims_ne_nil'With (qlog := qlog)) sys proof0 hsh0 0)
    ((finalPoly_ne_of_shardOkTensorWith (qlog := qlog)) (hshard 0 h0))
  have hsch0 := schedU_chain (T := binaryTail) hN hNp key hPre
    (ms := shardChainU m0 β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hlc
  obtain ⟨hβI, hγI, hA⟩ := prefixU_joint (G := unpinnedGrammar P key sys)
    (ms := shardChainU m0 β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hsch0 0) (hsch0 1) hlc rfl
  have hβI' : (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).1 = β := hβI
  have hγI' : (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.1 = γ := hγI
  have hA' : RA .v6Batch l (unpinnedGrammar P key sys) (shardChainU m0 β γ 0 proof0 claims0 sys.fri)
      2 [.ext γ] sγ (lcOfU (idealChal s₀ f) UStateTensor.init sys pre).2.2 := hA
  refine (verifyBatchTensor_of_jointWith (qlog := qlog)) (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
    (idealChal s₀ f) (some (v6BatchInit key)) UStateTensor.init sys b
    (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro x hx hsx
  rw [hlc0] at hsx ⊢
  obtain ⟨hxh, -⟩ := mem_zip_zipIdx hx
  have hk : x.2 < pre.headers.size := (Array.getElem?_eq_some_iff.mp hxh).1
  exact (shardU_jointWith (qlog := qlog)) hc hN hNp hfslots hslots hPre
    ((Nat.le_of_lt hk).trans (hshards.trans hN.shards)) hxh H₁ H₂ x.1.2 rfl rfl hA' hsx

/-- **The walk.** The binary batch verifier that accepts, with the log-strict challenger of a log
whose rounds carry the challenges of `f`, a batch passing the profile's preamble checks accepts
it with the ideal challenger of `f`. -/
theorem unpinned_walk {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (unpinnedGrammar P key sys) s₀ f)
    (b : Wire.Batch) (hpreOk : P.preambleOk sys b = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys b = true) :
    verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys b = true :=
  unpinned_walkWith (qlog := Stark.quotientLog) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (hc := hc) (b := b) (hpreOk := hpreOk) (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict)

end Walk

/-! ## The transcript simulator -/

section Simulation

open ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3

/-- **The transcript simulator of the byte-level batch check**: a computation of
`Profile.batchCheckOf` with at most `N` queries, a predicate on logs that its accepting runs from
a log without new queries satisfy, and an `IdealSimulator` for that predicate and the ideal batch
verifier of the profile's arity, with at most `c` coordinate queries per byte-level query. -/
def BatchTranscriptSimulation (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c : ℕ) : Prop :=
  ∃ (verifyM : Batch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → Batch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    Nonempty (IdealSimulator fslots slots width s₀ z₀
      (fun f b => if P.multiArity then batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b
        else batchTensorPrunedSpongeAccepts s₀ starkModel sys f b) Accepts c)

/-- **The transcript simulator of the binary byte-level batch check exists**, with at most
`S + 11` coordinate queries per byte-level query (`S` the profile's bound on the number of
shards), for every key whose bounds are below the characteristic. -/
theorem batchTranscriptSimulation {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulation P key sys s₀ fslots slots 64
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  have hcoup := PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P key sys
  refine ⟨verifyM, StrictAcceptsBatch P key sys,
    prefixDigest (unpinnedGrammar P key sys).initBytes, hv, hfaith,
    ⟨simulator DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀
      (prefixDigest (unpinnedGrammar P key sys).initBytes) _ _ ?_⟩⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  simp only [hma, Bool.false_eq_true, ↓reduceIte]
  unfold batchTensorPrunedSpongeAccepts batchTensorPrunedAccepts
  exact unpinned_walk hNp hfslots hslots s₀ (hcoup l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

end Simulation

end Cryptix.CertiFRI.P3.UnpinnedWalk
