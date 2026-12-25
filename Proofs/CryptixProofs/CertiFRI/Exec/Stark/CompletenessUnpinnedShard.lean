import CryptixProofs.CertiFRI.Exec.Stark.CompletenessUnpinnedClaims

/-!
# Completeness of the verifier without pinning for one shard

The batch verifiers without pinning check every shard with `shardOkTensor` (binary folding) or
`shardOkTensorMultiArity` (variable-arity folding), `Cryptix/CertiFRI/Stark/Verifier.lean`. This file
proves that they accept the shard proof of the honest prover (`honestShardProofUnpinned`,
`Exec/Stark/HonestProverUnpinned.lean`) and its header, for given lookup challenges `β`, `γ`,
when:

* the system and the witness of the shard have the shape the verifier checks
  (`shardWitnessOk`, `rankOk`, `System.FixedOk`, `fixedTraceOk`), the parameters of the opening
  proof accept the shape of the claims (`pcsShapeOkU`), and the commitment to the fixed traces is
  the commitment of the input scheme to their low-degree extensions;
* the polynomials of the prover are honest (`ShardPolys.Honest`);
* the opening prover is complete (`PcsProver`) for the opening check (`pinnedPcsCheck`, the same
  tensor-batched check as the pinned verifier's);
* the out-of-domain point the verifier derives is good (`ShardPointsGoodU`);
* no claim of the shard has a vanishing lookup denominator.

The last two are the failure events of completeness.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The shard check of the verifier without pinning: `shardOkTensorMultiArity` if `multiArity`,
`shardOkTensor` otherwise. -/
def shardOkTensorOf [BEq D] [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D) (s : σ) (β γ : EF)
    (shard : ℕ) (header : ShardHeader F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  if multiArity then shardOkTensorMultiArity inputMmcs friMmcs chal sys s β γ shard header proof
  else shardOkTensor inputMmcs friMmcs chal sys s β γ shard header proof

/-- The condition of the opening prover at the call the honest proof without pinning of the shard
at position `h` makes: at the state after `ζ`, on the committed data of the shard and its opening
claims. -/
def ShardPreU {IP CP : Type}
    {check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool}
    (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)
    (prover : PcsProver M commitIn check) (w : ShardWitness F) (P : ShardPolys K) (s : σ)
    (β γ : EF) (h : ℕ) : Prop :=
  prover.pre
    (mainChallenges chal (chal.observe s (observeNat h))
      (honestShardProofUnpinned M sys T commitIn chal prover.prove w P
        (chal.observe s (observeNat h)) β γ)).state
    sys.fri
    (shardCommitted M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ w.claims).2)
      (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat h))
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P
          (chal.observe s (observeNat h)) β γ)).alpha))
    (openingClaims sys
      (honestShardProofUnpinned M sys T commitIn chal prover.prove w P
        (chal.observe s (observeNat h)) β γ)
      (mainChallenges chal (chal.observe s (observeNat h))
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P
          (chal.observe s (observeNat h)) β γ)).zeta)

/-- **Completeness for one shard without pinning.** For the lookup challenges `β`, `γ` and the
shard's position `h`, the shard check of the verifier without pinning (binary or variable-arity
folding) accepts the header and the proof of the honest prover, under the hypotheses listed in
the module docstring. -/
theorem shardOkTensorOf_honest [BEq D] [LawfulBEq D] [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (s : σ) (β γ : EF) (h : ℕ)
    (hclaims : (claimsAccumulator β γ w.claims).1 = true)
    (hP : P.Honest M sys T w (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ w.claims).2))
    (hgood : ShardPointsGoodU M sys w
      (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat h))
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P
          (chal.observe s (observeNat h)) β γ)).zeta))
    (hpre : ShardPreU M sys T commitIn chal prover w P s β γ h := by trivial) :
    shardOkTensorOf multiArity inputMmcs friMmcs chal sys s β γ h
      (honestHeader M sys commitIn w P)
      (honestShardProofUnpinned M sys T commitIn chal prover.prove w P
        (chal.observe s (observeNat h)) β γ) = true := by
  have hiff := isNone_iff_of_commit M sys T commitIn hcommit
  have hpcs0 := hpcs
  set d := ExtensionOps.degree (F := F) (EF := EF)
  set s' := chal.observe s (observeNat h)
  set βK := M.ext.toModel β
  set γK := M.ext.toModel γ
  set accK := M.ext.toModel (claimsAccumulator β γ w.claims).2
  set stage2 := commitIn (stage2Mats M sys w P βK γK accK)
  set accs : Array EF :=
    ((activeIndices w.active).zipIdx.map fun p => rep M (P.accOut βK γK accK p.2)).toArray
  set a := chal.sampleExt (chal.observeAll s' (.digest stage2 :: accs.toList.map .ext))
  set αK := M.ext.toModel a.1
  set quot := commitIn (quotientMats M sys w P βK γK accK αK)
  set z := chal.sampleExt (chal.observe a.2 (.digest quot))
  set op := prover.prove z.2 sys.fri (shardCommitted M sys T w P βK γK accK αK)
    (openingClaims sys
      (shardSkeleton M sys T commitIn w P βK γK accK αK (M.ext.toModel z.1) stage2 quot
        (emptyFriProof (F := F) (EF := EF) (D := D))) z.1)
  set prf := shardSkeleton M sys T commitIn w P βK γK accK αK (M.ext.toModel z.1) stage2 quot op
  have hproof : honestShardProofUnpinned M sys T commitIn chal prover.prove w P s' β γ = prf :=
    rfl
  have hch : mainChallenges chal s' prf = ⟨a.1, z.1, z.2⟩ := rfl
  rw [hproof, hch] at hgood
  rw [hproof]
  simp only [pcsShapeOkU, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hpcs
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hle⟩, hcap⟩ := hpcs
  have hmemS : ∀ pos < (activeIndices w.active).length,
      ∃ m ∈ (starkShape sys d w.active w.logDegrees).flatten,
        m.logDegree = w.logDegrees.getD pos 0 := by
    intro pos hpos
    obtain ⟨ci, hci⟩ := exists_mem_zipIdx hpos
    exact ⟨⟨w.logDegrees.getD pos 0, (sys.circuits.getD ci default).mainWidth, 2⟩,
      List.mem_flatten.mpr ⟨traceShapes (activeIndices w.active) w.logDegrees
        (fun ci => (sys.circuits.getD ci default).mainWidth) 2, by simp [starkShape],
        List.mem_map.mpr ⟨(ci, pos), hci, rfl⟩⟩, rfl⟩
  have htwo : ∀ pos < (activeIndices w.active).length,
      w.logDegrees.getD pos 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro pos hpos
    obtain ⟨m, hm, hk⟩ := hmemS pos hpos
    rw [← hk]
    exact (le_logMaxHeight hm).trans hle
  have hshape : Stark.shapeOk sys prf = true :=
    shapeOk_skeleton M sys T commitIn hrank hT hiff w P hw _ _ _ _ _ _ _ _
  have hzeta : zetaOk prf z.1 = true :=
    zetaOk_of_good M prf z.1 hgood.1 fun pos hpos => hgood.2.1 pos hpos
  have hcl : claimShape (openingClaims sys prf z.1) = starkShape sys d w.active w.logDegrees :=
    claimShape_skeletonU M sys T commitIn hrank hT hiff w P hw βK γK accK αK z.1 stage2 quot op
  have hcapOk : tensorCapOk sys.fri (claimShape (openingClaims sys prf z.1)) = true := by
    rw [hcl]; exact hcap
  have hpcsOk := pcsCheck_honestU M sys T commitIn _ prover hrank hT hcommit w P hw
    hpcs0 βK γK accK αK z.1 z.2 hP hgood hpre
  have hcons : constraintsOk sys prf β γ (claimsAccumulator β γ w.claims).2 a.1 z.1 = true :=
    constraintsOk_skeleton M sys T commitIn hfixed hrank w P hw β γ _ a.1 z.1 stage2 quot op hP
      (fun pos hpos => by have := htwo pos hpos; omega) fun pos hpos => hgood.2.1 pos hpos
  unfold shardOkTensorOf
  cases multiArity
  · simp only [pinnedPcsCheck, Bool.false_eq_true, ↓reduceIte] at hpcsOk
    simp only [Bool.false_eq_true, ↓reduceIte, shardOkTensor, checkAfterChallengesTensor,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨hshape, rfl⟩, rfl⟩, rfl⟩, hclaims, ⟨⟨⟨hzeta, hcapOk⟩, hpcsOk⟩, hcons⟩⟩
  · simp only [pinnedPcsCheck, ↓reduceIte] at hpcsOk
    simp only [↓reduceIte, shardOkTensorMultiArity, checkAfterChallengesTensorMultiArity,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨hshape, rfl⟩, rfl⟩, rfl⟩, hclaims, ⟨⟨⟨hzeta, hcapOk⟩, hpcsOk⟩, hcons⟩⟩

end Cryptix.CertiFRI.Exec.Stark
