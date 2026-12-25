import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSponge
import CryptixProofs.CertiFRI.Exec.Stark.StatePinnedMulti

/-!
# A shard of the pinned batch verifier over the incremental sponge (variable arity)

The variable-arity counterpart of the shard part of `Exec/Stark/SoundnessPinnedSponge.lean`: the
pinned batch verifier with `multiArity` (`verifyBatchTensorMultiArityPinned`) checks the opening
proof of a shard with `verifyClaimsFromTensorMultiArity`, with the schedule `scheduleOfShape` of
the pinned shape. The chain of a shard is `nextMsgPinned true`; its rounds before the opening
protocol are those of the binary verifier.

## Main results

* `shardCompPinnedMultiSponge`: the computation of the experiment for one shard: derive the chain,
  restore the pruned Merkle paths (`restorePinnedPathsMultiHashM`), run the compiled
  variable-arity verifier of the opening protocol of the pinned shape. Its queries are bounded by
  the budget of the binary shard, `shardQueriesPinnedSponge`.
* `unprune_checkPinnedMulti`: an accepted shard with pruned paths has its paths restored by the
  experiment, and the restored proof passes the checks with Merkle paths.
* `shard_goodPinnedMultiSponge`: deterministic soundness of one shard in a good log.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  projHashLog_append projHashLog_dlookup queryBound_mapHashToSponge run_mapHashToSponge
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The computation of the experiment for one shard -/

section CompMulti

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (B : Bounds)

/-- The restoration of the pruned Merkle paths of the opening proof of a shard of the pinned
verifier with variable-arity folding, on the hash oracle, at the challenges of its chain `t`: `z₀`
(round `0`), `ζ` (round `4`), the tensor challenges (round `5`), the folding challenges and the
query indices. -/
noncomputable def restorePinnedPathsMultiHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (5 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    OracleComp (HashOnlyAnswer K D) (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri _ htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let pf0 := modelProofMulti M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  let ζ := rep M (tFieldAt (chalsOf t) 4)
  let z0 := rep M (tFieldAt (chalsOf t) 0)
  let msg0 := viewMulti M.toFieldModel sys.fri shape arities
    (messagesMulti sys.fri arities
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
      (claimValues (openingClaimsPinned sys pproof ζ z0 pins)) pproof.openingProof 0)
  let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
  let βM := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
  let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  (mapM_oc (fun b : Fin P.batches =>
      let pruned := match pproof.openingProof.inputOpenings[b.val]? with
        | some o => o.openingProof
        | none => ⟨#[]⟩
      restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        (P.dims b)
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf0.inputRows b))
        pruned)
    (List.finRange P.batches)).bind fun inOpts =>
    (mapM_oc (fun i : ℕ =>
        let pruned := match pproof.openingProof.commitPhaseOpenings[i]? with
          | some o => o.openingProof
          | none => ⟨#[]⟩
        restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
          (P.commitDims i)
          (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
                pf0 msg0 rT βM (idxM k) k i)])
          pruned)
      (List.range P.rounds)).bind fun comOpts =>
      match inOpts.mapM id, comOpts.mapM id with
      | some inL, some comL => .pure (some (inL.toArray, comL.toArray))
      | _, _ => .pure none

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_restorePinnedPathsMultiHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (5 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).QueryBound
      (modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifierQueries := by
  unfold restorePinnedPathsMultiHashM
  dsimp only
  set P := modelParamsMulti M.toFieldModel sys.fri
    (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
    (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
    (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  refine (QueryBound.bind
    (n := P.batches * (P.queries * (3 * P.n + 1)))
    (m := P.rounds * (P.queries * (3 * P.n + 1)) + 0)
    ?_ fun _ =>
      QueryBound.bind (n := P.rounds * (P.queries * (3 * P.n + 1))) (m := 0)
        ?_ fun _ => ?_).mono ?_
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun b => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hle := P.height_le b
      dsimp only [P] at hle ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.finRange _)).mono ?_
    rw [List.length_finRange]
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun i => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hdim : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
        simp only [Compiled.MultiParams.commitDims, List.toList_toArray, Merkle.maxLogHeight]
        omega
      dsimp only [P] at hdim ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.range _)).mono ?_
    rw [List.length_range]
  · split <;> exact queryBound_pure _ 0
  · dsimp only [P]; simp only [Compiled.MultiParams.verifierQueries]; ring_nf; omega

/-- **The oracle queries of verifying one pruned shard of the pinned verifier with variable-arity
folding on a sponge oracle**: derive the chain of the shard (`nextMsgPinned true`), restore the
pruned paths, and run the compiled variable-arity verifier of the opening protocol of the pinned
shape. It rejects when `sys.fri.maxLogArity = 0`, for which the schedule is not defined. -/
noncomputable def shardCompPinnedMultiSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) : OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  if hcap : 0 < sys.fri.maxLogArity then
  if h : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) then
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri _ h)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    (deriveSpongeA s₀ (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins)
      (pinnedSpongeDigCap B) (5 + (P.rounds + 2))).bind fun
      | none => .pure false
      | some (_, t) =>
        (mapHashToSponge (restorePinnedPathsMultiHashM M sys hcap pproof pins h t)).bind fun
          | none => .pure false
          | some (inPaths, comPaths) =>
            let proof := pproof.withPaths inPaths comPaths
            let ζ := rep M (tFieldAt (chalsOf t) 4)
            let z0 := rep M (tFieldAt (chalsOf t) 0)
            mapHashToSponge
              (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
                (tensorCoordMulti sys.fri shape arities)
                (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
                (fun j => viewMulti M.toFieldModel sys.fri shape arities
                  (messagesMulti sys.fri arities
                    ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
                    (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
                    (claimValues (openingClaimsPinned sys proof ζ z0 pins))
                    proof.openingProof j))
                (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
                (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
                (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
                  (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n))
  else .pure false
  else .pure false

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardCompPinnedMultiSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) :
    (shardCompPinnedMultiSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B pproof m0 pm mid pins).QueryBound
      (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  unfold shardCompPinnedMultiSponge
  by_cases hcap : 0 < sys.fri.maxLogArity
  · rw [dite_eq_left hcap]
    by_cases h : logMaxHeight sys.fri.logBlowup
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
          TwoAdicOps.twoAdicity (F := F)
    · rw [dite_eq_left h]
      dsimp only
      let P := modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ h) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
      have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
      have hbatches : P.batches ≤ 4 := by
        show (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length ≤ 4
        unfold starkShapePinned
        cases sys.preprocessedCommit <;> exact Nat.le_of_ble_eq_true rfl
      have hsteps : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤
          pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
        deriveSpongeQueries_mono _ (by omega)
      have hvq : P.verifierQueries ≤
          (4 + TwoAdicOps.twoAdicity (F := F)) *
            (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
        unfold Compiled.MultiParams.verifierQueries
        exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
      refine QueryBound.mono
        ((queryBound_deriveSpongeA s₀ _ _ _).bind (m := P.verifierQueries + P.verifierQueries)
          fun optD => ?_) ?_
      · rcases optD with _ | ⟨_, t⟩
        · exact queryBound_pure _ _
        · refine (queryBound_mapHashToSponge
            (queryBound_restorePinnedPathsMultiHashM M sys hcap pproof pins h t)).bind
            (m := P.verifierQueries) fun optR => ?_
          rcases optR with _ | ⟨inPaths, comPaths⟩
          · exact queryBound_pure _ _
          · exact queryBound_mapHashToSponge
              (Compiled.MultiParams.queryBound_verifyWithTensor _ _ _ _ _ _ _ _ _)
      · unfold shardQueriesPinnedSponge
        exact Nat.add_le_add hsteps (by omega)
    · rw [dite_eq_right h]; exact queryBound_pure _ _
  · rw [dite_eq_right hcap]; exact queryBound_pure _ _

end CompMulti

/-! ## Restoring the pruned paths of an accepted shard -/

section UnpruneMulti

variable (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- `unprune_checkPinnedMulti`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem unprune_checkPinnedMultiWith {qlog : Circuit F → ℕ}
    (hfixed : sys.FixedOk)
    (f : ∀ x, STAns F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) (hshape : Stark.shapeOkWith qlog sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true) (β γ acc z0 : EF) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer f (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
          0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer f (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
          2).field)
    (hs : UAtTensor (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
      (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hcheck : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel) sys
      pproof s β γ acc z0 pins = true) :
    ∃ (htwo : logMaxHeight sys.fri.logBlowup
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
          TwoAdicOps.twoAdicity (F := F))
      (inPaths comPaths : Array (Array (List D))),
      (∀ g : ∀ x, HashOnlyAnswer K D x, hasherOf g = hasherOf f →
        (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo
          (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins)
            (5 + ((modelParamsMulti M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri
                (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).rounds + 2)))).run g = some (inPaths, comPaths)) ∧
      checkAfterChallengesPinned true (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel)
        sys (pproof.withPaths inPaths comPaths) s β γ acc z0 pins = true := by
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) true
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms := fun j => next j (fsTranscriptA f next j)
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set ζ := Function.surjInv M.surj (answer f ms 4).field
  have hlast : ∀ j, tLastField (fsTranscriptA f next (j + 1)) = (answer f ms j).field :=
    tLastField_fsTranscriptA f next
  have hansN : ∀ n j, j < n → tAnsAt (chalsOf (fsTranscriptA f next n)) j = answer f ms j :=
    fun n j hj => tAnsAt_chalsOf_fsTranscriptA f next hj
  have hz0' : rep M (tFieldAt (chalsOf (fsTranscriptA f next 5)) 0) = z0 := by
    rw [hz0]; show rep M (tAnsAt _ 0).field = _; rw [hansN 5 0 (by omega)]; rfl
  have h3 : ms 3 = (.ext γ :: mid) ++ secondMessage pproof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA f next 3))) ::
      (mid ++ secondMessage pproof) = _
    rw [hlast 2, hγ]; rfl
  have h4 : ms 4 = [.digest pproof.quotientCommit] := rfl
  have h5 : ms (4 + 1) =
    (claimValues (openingClaimsPinned sys pproof ζ z0 pins)).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
      (rep M (tLastField (fsTranscriptA f next 5)))
      (rep M (tFieldAt (chalsOf (fsTranscriptA f next 5)) 0)) pins)).toList = _
    rw [hlast 4, hz0']; rfl
  have hsh : claimShape (openingClaimsPinned sys pproof ζ z0 pins) = shape := by
    rw [(claimShape_openingClaimsPinnedWith (qlog := qlog)) sys pproof hshape hfixed ζ z0 pins hpins, ← M.degree_eq]
  have hC : ∀ i < arities.length,
      ms (4 + 1 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
    rw [show 4 + 1 + 1 + i = i + 6 by omega]
    show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
      (i + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_sub_cancel]
    rfl
  have hF : ms (4 + 1 + 1 + arities.length) =
      finalMessageMulti arities pproof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
    rw [show 4 + 1 + 1 + arities.length = arities.length + 6 by omega]
    show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
      (arities.length + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
    rfl
  obtain ⟨hαs, hζs, a4⟩ := mainChallenges_ufree
    (IP := (prunedMmcs (inputHasher M.toFieldModel (hasherOf f))).MultiProof)
    (CP := (prunedMmcs (friHasher M.toFieldModel (hasherOf f))).MultiProof) M f pproof hs h3 h4
  have hcheck' := hcheck
  simp only [checkAfterChallengesPinned, Bool.and_eq_true, ↓reduceIte] at hcheck'
  obtain ⟨⟨⟨⟨hz, hpp⟩, htcap⟩, hv⟩, hc⟩ := hcheck'
  rw [hζs] at hz htcap hv
  rw [hαs, hζs] at hc
  have hact_ne : ¬ (activeIndices pproof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hne := claimValues_openingClaimsPinned_ne_nilWith (qlog := qlog) sys pproof hshape
    (M.degree_eq ▸ M.extData.d_pos) ζ z0 pins
  have hpos : 0 < tensorNumChallenges (maxWidth (claimShape (openingClaimsPinned
      sys pproof ζ z0 pins))) + tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (claimShape (openingClaimsPinned sys pproof ζ z0 pins))) := by
    rw [hsh]
    exact pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne pproof.logDegrees
  obtain ⟨hu, hfs0, ch, hch0, hw, hcol, hopen, hcolW, hopenW, hβ, hpow, hidx⟩ :=
    verifyClaimsFromTensorMultiArity_ufree M f
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) sys.fri
      (openingClaimsPinned sys pproof ζ z0 pins) pproof.openingProof a4
      (fun h => hne (List.map_eq_nil_iff.mp h)) hpos h5 (by rw [hsh]; exact hC)
      (by rw [hsh]; exact hF) hv
  have hfs := hfs0
  have hch := hch0
  rw [hsh] at hfs hch hw hcol hopen hcolW hopenW hβ hpow hidx
  rw [show (4 : ℕ) + 1 = 5 from rfl] at hcol hopen
  rw [show (4 : ℕ) + 1 + 1 = 6 from rfl] at hβ hpow hidx
  have htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) := by
    have h := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.2
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  set t := fsTranscriptA f next (5 + (P.rounds + 2))
  have hans : ∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer f ms j := fun j hj =>
    hansN _ j hj
  have hζ_eq : rep M (tFieldAt (chalsOf t) 4) = ζ := by
    show rep M (tAnsAt (chalsOf t) 4).field = _
    rw [hans 4 (by omega)]; rfl
  have hz0_eq : rep M (tFieldAt (chalsOf t) 0) = z0 := by
    show rep M (tAnsAt (chalsOf t) 0).field = _
    rw [hans 0 (by omega), hz0]; rfl
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  set rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
  set βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
  set idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  set ζt := rep M (tFieldAt (chalsOf t) 4)
  set z0t := rep M (tFieldAt (chalsOf t) 0)
  set coms := (openingClaimsPinned sys pproof ζt z0t pins).map (·.commitment)
  set pts := claimPoints (openingClaimsPinned sys pproof ζt z0t pins)
  set vals := claimValues (openingClaimsPinned sys pproof ζt z0t pins)
  set msgM : ℕ → Compiled.Msg K D shape.length :=
    fun j => viewMulti M.toFieldModel sys.fri shape arities
      (messagesMulti sys.fri arities coms pts vals pproof.openingProof j)
  have hfs_t : Fri.shapeOkMultiArity (F := F) arities sys.fri shape coms pts vals
      pproof.openingProof = true := by
    dsimp only [coms, pts, vals]; rw [hζ_eq, hz0_eq]; exact hfs
  have hw_t : verifyWithTensorMulti (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) sys.fri shape arities coms pts vals
      pproof.openingProof ch = true := by
    dsimp only [coms, pts, vals]; rw [hζ_eq, hz0_eq]; exact hw
  have hag0 : AgreesTensorMulti M.toFieldModel sys.fri shape arities coms pts vals
      (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM :=
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => by
        dsimp only [rT, tensorChalOfAns]
        rw [hans 5 (by omega)]
        have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
        have hg : ch.schedule.colChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer f ms 5).fieldAt b.val) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer f ms 5).fieldAt k)) (tensorNumChallenges W) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      openChals := fun b => by
        dsimp only [rT, tensorChalOfAns]
        rw [hans 5 (by omega)]
        have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
        have hg : ch.schedule.openChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer f ms 5).fieldAt (tensorNumChallenges W + b.val)) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer f ms 5).fieldAt (tensorNumChallenges W + k)))
            (tensorNumChallenges Mopen) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      beta := fun i hi => by
        dsimp only [βM]
        have hi' : i < P.rounds := hi
        rw [ite_eq_left hi', tFieldAt, hans (6 + i) (by omega), hβ, Transcript.getD_map_range,
          ite_eq_left hi, Function.surjInv_eq M.surj]
      index := fun k => by
        dsimp only [idxM]
        rw [hans (6 + P.rounds) (by omega), hidx, Transcript.getD_map_range, ite_eq_left k.isLt]
        rfl }
  obtain ⟨inPaths, comPaths, hinMapM, hcomMapM, hwithUnpruned⟩ :=
    unprune_verifyWithTensorMulti_pruned M f sys.fri shape arities
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) htwo coms pts vals pproof ch msgM
      rT βM idxM hfs_t hag0 hw_t
  refine ⟨htwo, inPaths, comPaths, fun g hg => ?_, ?_⟩
  · unfold restorePinnedPathsMultiHashM
    simp only [run_bind, run_mapM_oc, run_restorePathsM, hg]
    erw [hinMapM, hcomMapM]
    simp
  · obtain ⟨hαw, hζw, -⟩ := mainChallenges_ufree
      (IP := (merkleMmcs (inputHasher M.toFieldModel (hasherOf f))).MultiProof)
      (CP := (merkleMmcs (friHasher M.toFieldModel (hasherOf f))).MultiProof) M f
      (pproof.withPaths inPaths comPaths) hs h3 h4
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, ↓reduceIte,
      verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity, verifyFromTensorWithSchedule]
    rw [hζw, hαw]
    refine ⟨⟨⟨⟨hz, hpp⟩, htcap⟩, hu, ?_, ?_⟩, hc⟩
    · refine (withPaths_friShapeOkMultiArity _ sys.fri _ _ _ _ pproof inPaths comPaths).trans ?_
      exact hfs0
    · have hwu := hwithUnpruned
      dsimp only [coms, pts, vals] at hwu
      rw [hζ_eq, hz0_eq] at hwu
      have hch_w : transcriptFromTensorMulti (uChallengerTensor f M.toFieldModel)
          (mainChallenges (uChallengerTensor f M.toFieldModel) s
            (pproof.withPaths inPaths comPaths)).state sys.fri shape arities
          (claimValues (openingClaimsPinned sys pproof ζ z0 pins))
          (pproof.withPaths inPaths comPaths).openingProof = ch := hch.symm
      suffices ∀ sh : ClaimShape, sh = shape →
          verifyWithTensorMulti (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
            (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) sys.fri sh
            (scheduleOfShape sys.fri sh)
            ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
            (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
            (claimValues (openingClaimsPinned sys pproof ζ z0 pins))
            (pproof.withPaths inPaths comPaths).openingProof
            (transcriptFromTensorMulti (uChallengerTensor f M.toFieldModel)
              (mainChallenges (uChallengerTensor f M.toFieldModel) s
                (pproof.withPaths inPaths comPaths)).state sys.fri sh (scheduleOfShape sys.fri sh)
              (claimValues (openingClaimsPinned sys pproof ζ z0 pins))
              (pproof.withPaths inPaths comPaths).openingProof) = true from
        this _ hsh
      rintro sh rfl
      rw [hch_w]
      exact hwu

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **Restoring the pruned paths of an accepted shard of the pinned verifier with variable-arity
folding.** If the checks of a shard after the shared challenges accept a proof with pruned paths
against an oracle `f`, at the challenges of the chain of the shard, then the experiment's
restoration of its paths succeeds (for any hash oracle with the hasher of `f`), and the restored
proof passes the same checks with Merkle paths. -/
theorem unprune_checkPinnedMulti (hfixed : sys.FixedOk)
    (f : ∀ x, STAns F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true) (β γ acc z0 : EF) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer f (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
          0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer f (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
          2).field)
    (hs : UAtTensor (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
      (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hcheck : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel) sys
      pproof s β γ acc z0 pins = true) :
    ∃ (htwo : logMaxHeight sys.fri.logBlowup
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
          TwoAdicOps.twoAdicity (F := F))
      (inPaths comPaths : Array (Array (List D))),
      (∀ g : ∀ x, HashOnlyAnswer K D x, hasherOf g = hasherOf f →
        (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo
          (fsTranscriptA f (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins)
            (5 + ((modelParamsMulti M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri
                (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).rounds + 2)))).run g = some (inPaths, comPaths)) ∧
      checkAfterChallengesPinned true (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel)
        sys (pproof.withPaths inPaths comPaths) s β γ acc z0 pins = true :=
  unprune_checkPinnedMultiWith (qlog := Stark.quotientLog) (hfixed := hfixed) (f := f)
    (pproof := pproof) (m0 := m0) (pm := pm) (mid := mid) (pins := pins) (hshape := hshape)
    (hpins := hpins) (β := β) (γ := γ) (acc := acc) (z0 := z0) (s := s) (hz0 := hz0) (hγ := hγ)
    (hs := hs) (hcheck := hcheck) ..

end UnpruneMulti

/-! ## One shard in a good log -/

section ShardSpongeMulti

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- `shard_goodPinnedMultiSponge`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodPinnedMultiSpongeWith {qlog : Circuit F → ℕ}
    (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals →
      sdoomedPinnedLWith qlog M sys V θ B (pinPcsMulti M sys θ) msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    (β γ acc z0 : EF) {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (.ext γ :: (mid ++ secondMessage pproof))]? = some hdr)
    (hy : (pinsOf sys pre pm).getD (V.shard (.ext γ :: (mid ++ secondMessage pproof))) #[] = pins)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOkWith qlog sys pproof = true) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0
        pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0
        pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 1).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0
        pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      PinnedTranscript P m0 pm l (M.ext.toModel z0) (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_checkPinnedMultiWith (qlog := qlog) M sys hcap hfixed
    (spongeToFS s₀ f) pproof m0 pm mid pins hshape hpins
      β γ acc z0 s hz0 hγ hs hcheck
  have hnextEq := withPaths_nextMsgPinned (fslots := fslots) (slots := slots) (width := width)
    M sys true pproof m0 pm mid pins inPaths comPaths
  set proofU := pproof.withPaths inPaths comPaths
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set PP := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set rMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  set fFS := spongeToFS s₀ f
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) true
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms := fun j => next j (fsTranscriptA fFS next j)
  have hP_rounds : PP.rounds ≤ TwoAdicOps.twoAdicity (F := F) := PP.rounds_le.trans htwo
  have hPR : PP.rounds = arities.length := rfl
  have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (PP.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  unfold shardCompPinnedMultiSponge at hout
  rw [dite_eq_left hcap, dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgPinned_le true M sys B _ m0 pm mid pins hm0 hpm hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := hrestOut.prefix.trans (hver.prefix.trans hl₁)
    have hl'' : l'' <+: l := hver.prefix.trans hl₁
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'')
    obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
      outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_mapHashToSponge, htl_eq, hrestRun _ (hasherOf_spongeToFS s₀ f).symm] at h1
      exact h1.symm
    subst hoptEq
    dsimp only at hver
    -- The logical chain.
    have hdl := doomedL_of_goodLogSponge hgood hnil (hsc_le.trans hr_le) (hsup.of_prefix hl'l)
    rw [hcol_sc] at hdl
    dsimp only at hdl
    set msgsF : List (IMsg F EF D K) := t.msgs.map fun m =>
      (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
    have hlenF : msgsF.length = 5 + (PP.rounds + 2) := by
      simp only [msgsF, List.length_map, Transcript.length_msgs]
      rfl
    have hrawF : ∀ j < msgsF.length, rawAt msgsF j = ms j := fun j hj => by
      have hj' : j < 5 + (PP.rounds + 2) := hlenF ▸ hj
      simp only [rawAt, msgsF, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
    have hcomF : ∀ j < msgsF.length, comAt msgsF j =
        (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root
          else fun _ _ _ => none) := fun j hj => by
      have hj' : j < 5 + (PP.rounds + 2) := hlenF ▸ hj
      simp only [comAt, msgsF, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
    have hansF : ∀ j < msgsF.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
      rw [htl_eq]
      exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlenF ▸ hj)
    have hfieldF : ∀ j < msgsF.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field :=
      fun j hj => congrArg UTensorAns.field (hansF j hj)
    have hlast := tLastField_fsTranscriptA_S fFS next
    obtain ⟨hpref, hshard⟩ := hP _ _ hdl
    have hz0t : rep M (tFieldAt (chalsOf t) 0) = z0 := by
      rw [hfieldF 0 (by omega), hz0]; rfl
    have hy1 : rawAt msgsF 1 = pm := hrawF 1 (by omega)
    rw [hz0t, hy1] at hshard
    -- The messages of the chain.
    have h3 : ms 3 = .ext γ :: (mid ++ secondMessage proofU) := by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 3))) ::
        (mid ++ secondMessage (pproof.withPaths #[] #[])) = _
      rw [hlast 2, hγ]; rfl
    have h5 : ms 5 = (claimValues (openingClaimsPinned sys proofU
        (Function.surjInv M.surj (answer fFS ms 4).field) z0 pins)).toList.map .ext := by
      show List.map Observation.ext (claimValues (openingClaimsPinned sys
        (pproof.withPaths #[] #[]) (rep M (tLastField (fsTranscriptA fFS next 5)))
        (rep M (tFieldAt (chalsOf (fsTranscriptA fFS next 5)) 0)) pins)).toList = _
      have hz5 : rep M (tFieldAt (chalsOf (fsTranscriptA fFS next 5)) 0) = z0 := by
        rw [hz0]; show rep M (tAnsAt _ 0).field = _
        rw [tAnsAt_chalsOf_fsTranscriptA_S fFS next (show 0 < 5 by omega)]; rfl
      rw [hlast 4, hz5]; rfl
    have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
      fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
    have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l :=
      committedRow_projHashLog l
    have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
      committedRow_projHashLog l₁
    have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
    have hl'₁ : l' <+: l₁ := hrestOut.prefix.trans hver.prefix
    obtain ⟨act, stage1, logs, claims⟩ := hdr
    dsimp only at hactive hstage1 hlogs hacc
    subst hactive hstage1 hlogs
    have hres := shard_goodPinnedMulti_of_doomedLWith (qlog := qlog) M sys hcap V θ B hfixed hheightOk hθρ hθ1
      (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
      (hasherOf_spongeToFS s₀ f).symm proofU m0 mid hmid hdec hpre
      (ms := ms) (claims := claims) (by rw [h3]; exact hhdr) (y := pm) (by rw [h3]; exact hy)
      hpins (shape := shape) rfl htwo rfl (msgs := shiftP msgsF) (chals := (chalsOf t).drop 1)
      (by
        rw [length_shiftP (by omega), hlenF]
        show 5 + (PP.rounds + 2) - 1 = 4 + (PP.rounds + 2)
        omega)
      (by rw [rawAt_shiftP_zero]; exact hrawF 0 (by omega))
      (fun j hj => by
        rw [rawAt_shiftP_succ]
        exact hrawF (j + 2) (by rw [length_shiftP (by omega)] at hj; omega))
      (fun j hj => by
        rw [tAnsAt_drop_one]
        exact hansF (j + 1) (by rw [length_shiftP (by omega)] at hj; omega))
      hshard
      (fun root hroot => by
        rw [comAt_shiftP_zero, hcomF 0 (by omega), hcom_proj]
        have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
        exact ite_eq_left hmem)
      (by
        rw [comAt_shiftP_succ, hcomF 3 (by omega), hcom_proj]
        have hnil := digestsIn_base_nil hmid
        simp only [digestsIn] at hnil
        have hmem : proofU.stage2Commit ∈ digestsIn (ms 3) := by
          simp [h3, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
        exact ite_eq_left hmem)
      (by
        rw [comAt_shiftP_succ, hcomF 4 (by omega), hcom_proj]
        have hmem : proofU.quotientCommit ∈ digestsIn (ms 4) := by
          show pproof.quotientCommit ∈ digestsIn [.digest pproof.quotientCommit]
          simp [digestsIn]
        exact ite_eq_left hmem)
      (fun k hk => by
        have hkP : k < PP.rounds := hk
        have hj : 5 + (k + 1) < msgsF.length := by omega
        have hms : ms (5 + (k + 1)) =
            messagesMulti sys.fri arities #[] #[] #[] proofU.openingProof (k + 1) := by
          rw [show 5 + (k + 1) = k + 6 by omega]; rfl
        have hlt : k < arities.length := hk
        have hmem_dig : proofU.openingProof.commitPhaseCommits.getD k default ∈
            digestsIn (ms (5 + (k + 1))) := by
          rw [hms, messagesMulti, ite_eq_right (Nat.succ_ne_zero k),
            ite_eq_left (Nat.succ_le_of_lt hlt), Nat.add_sub_cancel]
          simp [digestsIn]
        have hmem_msg : ms (5 + (k + 1)) ∈ t.msgs := by
          rw [htl_eq]
          exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlenF ▸ hj))
        have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
            (proofU.openingProof.commitPhaseCommits.getD k default) :=
          (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega, comAt_shiftP_succ,
          show 4 + k + 2 = 5 + (k + 1) by omega, hcomF _ hj, hcom_proj₁]
        dsimp only
        rw [ite_eq_left hmem_dig]
        exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
      hshape β γ acc s (ζ := Function.surjInv M.surj (answer fFS ms 4).field) hβ hγ rfl rfl h3 rfl
      h5 (fun j => by rw [Nat.add_comm 6 j]; rfl) hs hacc hcheckUnp
      (rT := tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 5))
      (bF := fun i => if i < PP.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
      (idx := fun k => (tAnsAt (chalsOf t) (6 + PP.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) PP.n)
      (congrArg (tensorChalOfAns _ _) (hansF 5 (by omega)))
      (fun i => ite_congr rfl (fun hi => have hiP : i < PP.rounds := hi;
        hfieldF (6 + i) (by omega)) fun _ => rfl)
      (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
        (hansF (6 + PP.rounds) (by omega)))
      (by
        have hv := outcome_projHashLog hver
        have hζt : rep M (tFieldAt (chalsOf t) 4) =
            Function.surjInv M.surj (answer fFS ms 4).field := by
          rw [hfieldF 4 (by omega)]; rfl
        rw [hζt, hz0t] at hv
        exact hv)
    rw [hcom_proj] at hres
    refine ⟨hres, (logMaxHeight_starkShapePinned sys M.extData.d sys.fri.logBlowup _ _).symm ▸ htwo,
      msgsF, chalsOf t, hdl, by omega, by rw [length_chalsOfT]; omega, hrawF 0 (by omega),
      hrawF 1 (by omega), hcomF 0 (by omega),
      ?_, ?_, ?_⟩
    · rw [hfieldF 0 (by omega), hz0]
      exact (Function.surjInv_eq M.surj _).symm
    · rw [hfieldF 1 (by omega), hβ]
      exact (Function.surjInv_eq M.surj _).symm
    · rw [hfieldF 2 (by omega), hγ]
      exact (Function.surjInv_eq M.surj _).symm

/-- **Johnson-regime deterministic pruned sponge shard soundness under pinning, variable arity.**
As `shard_goodPinnedBinSponge`: in a good log for a state function `P` implying the pinned state
function with the variable-arity opening protocol, an accepted shard of the pinned verifier with
`multiArity`, whose computation in the experiment ran in a prefix of the log, has, for every
active circuit, a tuple of its Johnson ball under the committed rows of the log that takes the
claimed values at `z₀` and satisfies every constraint; its trace domains exist in the field; and
its logical chain is in state `P` (`PinnedTranscript`). -/
theorem shard_goodPinnedMultiSponge (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcsMulti M sys θ) msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    (β γ acc z0 : EF) {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (.ext γ :: (mid ++ secondMessage pproof))]? = some hdr)
    (hy : (pinsOf sys pre pm).getD (V.shard (.ext γ :: (mid ++ secondMessage pproof))) #[] = pins)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0
        pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0
        pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 1).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0
        pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      PinnedTranscript P m0 pm l (M.ext.toModel z0) (M.ext.toModel β) (M.ext.toModel γ) :=
  shard_goodPinnedMultiSpongeWith (qlog := Stark.quotientLog) (hcap := hcap) (V := V)
    (hfixed := hfixed) (hheightOk := hheightOk) (hθρ := hθρ) (hθ1 := hθ1) (hP := hP) (hnil := hnil)
    (hgood := hgood) (hf := hf) (pproof := pproof) (m0 := m0) (pm := pm) (mid := mid) (pins := pins)
    (hm0 := hm0) (hpm := hpm) (hmid := hmid) (hout := hout) (hl₁ := hl₁) (hdec := hdec)
    (hpre := hpre) (β := β) (γ := γ) (acc := acc) (z0 := z0) (hhdr := hhdr) (hy := hy)
    (hpins := hpins) (hactive := hactive) (hstage1 := hstage1) (hlogs := hlogs) (hdig := hdig)
    (hdigFixed := hdigFixed) (hshape := hshape) (s := s) (hz0 := hz0) (hβ := hβ) (hγ := hγ)
    (hs := hs) (hacc := hacc) (hcheck := hcheck)

end ShardSpongeMulti

end Cryptix.CertiFRI.Exec.Stark
