import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Pcs
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Constraints
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Points

/-!
# Completeness of the pinned verifier for one shard

The pinned batch verifier checks every shard with `shardOkPinned` (`Cryptix/CertiFRI/Stark/Pinned.lean`).
This file proves that it accepts the shard proof of the honest prover (`honestShardProof`,
`Exec/Stark/HonestProver.lean`) and its header, for given lookup challenges `β`, `γ` and pinning
point `z₀`, when:

* the system and the witness of the shard have the shape the verifier checks
  (`shardWitnessOk`, `rankOk`, `System.FixedOk`, `fixedTraceOk`), the parameters of the opening
  proof accept the shape of the claims (`pcsShapeOk`), and the commitment to the fixed traces is
  the commitment of the input scheme to their low-degree extensions;
* the polynomials of the prover are honest (`ShardPolys.Honest`): of degree below the trace
  height, with base-field values at base-field points, and, for every constraint challenge `α`,
  the folded constraints of every active circuit are the vanishing polynomial of its trace domain
  times its quotient;
* the opening prover is complete (`PcsProver`), and its condition `pre` holds at the call the
  honest proof makes (`ShardPre`; no condition for a prover without one);
* the out-of-domain point the verifier derives and the pinning point are good
  (`ShardPointsGood`): not zero, outside every trace domain and, with the successor of `ζ`, outside
  the coset of every committed matrix of the shard;
* no claim of the shard has a vanishing lookup denominator (the verifier's `claimsAccumulator`
  rejects such a claim).

The last two are the failure events of completeness; their probabilities are bounded in
`Theory/Stark/CompletenessEvents.lean`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-! ## The theorem -/

section Main

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The condition of the opening prover at the call the honest proof of the shard at position `h`
makes: at the state after `ζ`, on the committed data of the shard and its pinned opening claims. -/
def ShardPre {IP CP : Type}
    {check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool}
    (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)
    (prover : PcsProver M commitIn check) (w : ShardWitness F) (P : ShardPolys K) (s : σ)
    (β γ z0 : EF) (h : ℕ) : Prop :=
  prover.pre
    (mainChallenges chal (chal.observe s (observeNat h))
      (honestShardProof M sys T commitIn chal prover.prove w P (chal.observe s (observeNat h))
        β γ z0 (honestPins M sys T w P (M.ext.toModel z0)))).state
    sys.fri
    (shardCommitted M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ w.claims).2)
      (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat h))
        (honestShardProof M sys T commitIn chal prover.prove w P (chal.observe s (observeNat h))
          β γ z0 (honestPins M sys T w P (M.ext.toModel z0)))).alpha))
    (openingClaimsPinned sys
      (honestShardProof M sys T commitIn chal prover.prove w P (chal.observe s (observeNat h))
        β γ z0 (honestPins M sys T w P (M.ext.toModel z0)))
      (mainChallenges chal (chal.observe s (observeNat h))
        (honestShardProof M sys T commitIn chal prover.prove w P (chal.observe s (observeNat h))
          β γ z0 (honestPins M sys T w P (M.ext.toModel z0)))).zeta
      z0 (honestPins M sys T w P (M.ext.toModel z0)))


/-- **Completeness for one shard.** For the lookup challenges `β`, `γ`, the pinning point `z0` and
the shard's position `h`, the pinned shard check accepts the header and the proof of the honest
prover, with its values at `z0`, under the hypotheses listed in the module docstring. -/
theorem shardOkPinned_honest [BEq D] [LawfulBEq D] [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (_hinj : Function.Injective M.ext.toModel)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOk sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (s : σ) (β γ z0 : EF) (h : ℕ)
    (hclaims : (claimsAccumulator β γ w.claims).1 = true)
    (hP : P.Honest M sys T w (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ w.claims).2))
    (hgood : ShardPointsGood M sys w
      (M.ext.toModel (mainChallenges chal (chal.observe s (observeNat h))
        (honestShardProof M sys T commitIn chal prover.prove w P (chal.observe s (observeNat h))
          β γ z0 (honestPins M sys T w P (M.ext.toModel z0)))).zeta)
      (M.ext.toModel z0))
    (hpre : ShardPre M sys T commitIn chal prover w P s β γ z0 h := by trivial) :
    shardOkPinned multiArity inputMmcs friMmcs chal sys s β γ z0 h
      (honestHeader M sys commitIn w P) (honestPins M sys T w P (M.ext.toModel z0))
      (honestShardProof M sys T commitIn chal prover.prove w P (chal.observe s (observeNat h))
        β γ z0 (honestPins M sys T w P (M.ext.toModel z0))) = true := by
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
  set pins := honestPins M sys T w P (M.ext.toModel z0)
  set op := prover.prove z.2 sys.fri (shardCommitted M sys T w P βK γK accK αK)
    (openingClaimsPinned sys
      (shardSkeleton M sys T commitIn w P βK γK accK αK (M.ext.toModel z.1) stage2 quot
        (emptyFriProof (F := F) (EF := EF) (D := D))) z.1 z0 pins)
  set prf := shardSkeleton M sys T commitIn w P βK γK accK αK (M.ext.toModel z.1) stage2 quot op
  have hproof : honestShardProof M sys T commitIn chal prover.prove w P s' β γ z0 pins = prf := rfl
  have hch : mainChallenges chal s' prf = ⟨a.1, z.1, z.2⟩ := rfl
  rw [hproof, hch] at hgood
  rw [hproof]
  -- The shape of the claims and the heights.
  simp only [pcsShapeOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hpcs
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hle⟩, hcap⟩ := hpcs
  have hmemS : ∀ pos < (activeIndices w.active).length,
      ∃ m ∈ (starkShapePinned sys d w.active w.logDegrees).flatten,
        m.logDegree = w.logDegrees.getD pos 0 := by
    intro pos hpos
    obtain ⟨ci, hci⟩ := exists_mem_zipIdx hpos
    exact ⟨⟨w.logDegrees.getD pos 0, (sys.circuits.getD ci default).mainWidth, 3⟩,
      List.mem_flatten.mpr ⟨traceShapes (activeIndices w.active) w.logDegrees
        (fun ci => (sys.circuits.getD ci default).mainWidth) 3, by simp [starkShapePinned],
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
    zetaOk_of_good M prf z.1 hgood.1 fun pos hpos => (hgood.2.2.1 pos hpos).1
  have hpin : pinningPointOk sys.fri.logBlowup prf z0 = true := by
    refine pinningPointOk_of_good M _ prf z0 hgood.2.1 fun pos hpos => ⟨(hgood.2.2.1 pos hpos).2,
      htwo pos hpos, ?_⟩
    obtain ⟨m, hm, hk⟩ := hmemS pos hpos
    have := (hgood.2.2.2 m (by rw [M.degree_eq]; exact hm)).2.2
    rwa [hk] at this
  have hcl : claimShape (openingClaimsPinned sys prf z.1 z0 pins) =
      starkShapePinned sys d w.active w.logDegrees :=
    claimShape_skeleton M sys T commitIn hfixed hrank hT hiff w P hw βK γK accK αK z.1 z0 stage2
      quot op
  have hcapOk : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys prf z.1 z0 pins)) =
      true := by
    rw [hcl]; exact hcap
  have hpcsOk := pcsCheck_honest M sys T commitIn _ prover hfixed hrank hT hcommit w P hw
    hpcs0 βK γK accK αK z.1 z0 z.2 hP hgood hpre
  have hcons : constraintsOk sys prf β γ (claimsAccumulator β γ w.claims).2 a.1 z.1 = true :=
    constraintsOk_skeleton M sys T commitIn hfixed hrank w P hw β γ _ a.1 z.1 stage2 quot op hP
      (fun pos hpos => by have := htwo pos hpos; omega) fun pos hpos => (hgood.2.2.1 pos hpos).1
  simp only [shardOkPinned, checkAfterChallengesPinned, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨hshape, rfl⟩, rfl⟩, rfl⟩, hclaims, ⟨⟨⟨⟨hzeta, hpin⟩, hcapOk⟩, hpcsOk⟩, hcons⟩⟩

end Main

end Cryptix.CertiFRI.Exec.Stark
