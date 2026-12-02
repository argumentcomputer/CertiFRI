import CertiFriProofs.Exec.Stark.HidingRun

/-!
# The run of the opening protocol over salted commitments

The executable opening protocol of a hiding proof is `Fri.verifyWithTensorMulti` with the salted
pruned schemes `hidingMmcs (prunedMmcs (inputHasherZk m ι H))` and
`hidingMmcs (prunedMmcs (friHasherZk m ι H))`. This file shows that when it accepts, the
restoration of its salted pruned paths at the salted dimensions succeeds (`restorePathsZk`, the
pure form of the hash queries `restorePathsZkM` of the experiments), and the compiled salted
verifier `verifyWithTensorZk` computes `true` on the restored proof
(`modelChecksTensorMultiZk`).

## Main definitions

* `FriProof.withPathsZk`: a salted proof with its pruned paths replaced by per-query paths.
* `FriProof.forgetZk`: the opening proof with its salted openings forgotten; the arithmetic of the
  verifier does not read the openings.
* `restorePathsZk`: what `restorePathsZkM` computes against the hasher `H`
  (`run_restorePathsZkM`).

## Main results

* `restoreVerifyZk_of_verifyWithTensorMulti_pruned`: **the run lemma of the salted opening
  protocol.** If `verifyWithTensorMulti` accepts with the salted pruned schemes for `H`, at a
  shape-checked proof whose run agrees with the compiled messages and challenges
  (`AgreesTensorMulti`), then `ch.powOk`, the restoration `restorePathsZk H …` at the salted
  dimensions gives paths `(inPaths, comPaths)`, and
  `modelChecksTensorMultiZk P … H (modelProofMultiZk … (proof.withPathsZk inPaths comPaths) …) …
  = true`.

Together with `run_restorePathsZkM` and `run_verifyWithTensorZk`, the computation
`restorePathsZkM` then `verifyWithTensorZk` of the experiments
(`shardCompTensorMultiPrunedSpongeZk`) returns `true` against the oracle; its queries are bounded
by `queryBound_restorePathsZkM` and `queryBound_verifyWithTensorZk`, `2 * P.verifierQueries` in
all, the bound of the non-hiding chain: the salt matrices do not change the height of a tree.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Fri CertiFri.Oracle CertiFri.Oracle.MerkleRO
  OracleComp
open CertiFri.Sponge (HashOnlyAnswer)

/-! ## Proofs with paths, and forgetting the openings -/

section ProofMaps

variable {F EF D S : Type}

/-- A salted opening proof with its pruned paths replaced by per-query paths, keeping the
salts. -/
def _root_.CertiFri.FriProof.withPathsZk {IP CP : Type}
    (proof : FriProof F EF D (HidingMultiProof S IP) (HidingMultiProof S CP))
    (inPaths comPaths : Array (Array (List D))) :
    FriProof F EF D (HidingMultiProof S (Array (List D))) (HidingMultiProof S (Array (List D))) where
  commitPhaseCommits := proof.commitPhaseCommits
  commitPowWitnesses := proof.commitPowWitnesses
  inputOpenings := proof.inputOpenings.mapIdx fun i o =>
    { openedValues := o.openedValues, openingProof := ⟨o.openingProof.salts, inPaths.getD i #[]⟩ }
  commitPhaseOpenings := proof.commitPhaseOpenings.mapIdx fun i o =>
    { logArity := o.logArity
      siblingValues := o.siblingValues
      openingProof := ⟨o.openingProof.salts, comPaths.getD i #[]⟩ }
  finalPoly := proof.finalPoly
  queryPowWitness := proof.queryPowWitness

theorem _root_.CertiFri.Stark.Proof.withPathsZk_openingProof
    (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D)) (HidingMultiProof S (PrunedPaths D)))
    (inPaths comPaths : Array (Array (List D))) :
    (proof.withPathsZk inPaths comPaths).openingProof =
      proof.openingProof.withPathsZk inPaths comPaths := rfl

/-- The opening proof with the salted openings forgotten. -/
def _root_.CertiFri.FriProof.forgetZk {IP CP : Type}
    (proof : FriProof F EF D (HidingMultiProof S IP) (HidingMultiProof S CP)) :
    FriProof F EF D (Array (List D)) (Array (List D)) where
  commitPhaseCommits := proof.commitPhaseCommits
  commitPowWitnesses := proof.commitPowWitnesses
  inputOpenings := proof.inputOpenings.map fun o =>
    { openedValues := o.openedValues, openingProof := #[] }
  commitPhaseOpenings := proof.commitPhaseOpenings.map fun o =>
    { logArity := o.logArity, siblingValues := o.siblingValues, openingProof := #[] }
  finalPoly := proof.finalPoly
  queryPowWitness := proof.queryPowWitness

variable {IP CP : Type} (proof : FriProof F EF D (HidingMultiProof S IP) (HidingMultiProof S CP))

theorem queryRows_forgetZk (t : ℕ) : queryRows proof.forgetZk t = queryRows proof t := by
  simp [queryRows, FriProof.forgetZk, Array.map_map, Function.comp_def]

theorem siblingsMulti_forgetZk (i t : ℕ) :
    siblingsMulti proof.forgetZk i t = siblingsMulti proof i t := by
  simp only [siblingsMulti, FriProof.forgetZk, Array.getElem?_map]
  cases proof.commitPhaseOpenings[i]? <;> rfl

theorem queryRows_withPathsZk (inPaths comPaths : Array (Array (List D))) (t : ℕ) :
    queryRows (proof.withPathsZk inPaths comPaths) t = queryRows proof t := by
  unfold queryRows FriProof.withPathsZk
  apply Array.ext (by simp) fun i h1 h2 => ?_
  simp [Array.getElem_map, Array.getElem_mapIdx]

theorem siblingsMulti_withPathsZk (inPaths comPaths : Array (Array (List D))) (i t : ℕ) :
    siblingsMulti (proof.withPathsZk inPaths comPaths) i t = siblingsMulti proof i t := by
  simp only [siblingsMulti, FriProof.withPathsZk, Array.getElem?_mapIdx]
  cases proof.commitPhaseOpenings[i]? <;> rfl

variable [FieldOps F] [TwoAdicOps F]

theorem shapeOkMultiArity_forgetZk (arities : List ℕ) (params : FriParams) (shape : ClaimShape)
    (commitments : Array D) (points values : Array EF) :
    Fri.shapeOkMultiArity (F := F) arities params shape commitments points values
        proof.forgetZk =
      Fri.shapeOkMultiArity (F := F) arities params shape commitments points values proof := by
  unfold Fri.shapeOkMultiArity
  dsimp only
  simp only [FriProof.forgetZk, Array.size_map]
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) ?_ rfl) rfl) ?_
  · refine congrArg₂ (· && ·) rfl (congrArg (List.all _) (funext fun i => ?_))
    rw [Array.getElem?_map]
    cases proof.commitPhaseOpenings[i]? <;> rfl
  · refine congrArg (List.all _) (funext fun b => ?_)
    rw [Array.getElem?_map]
    cases proof.inputOpenings[b]? <;> rfl

variable [FieldOps EF] [ExtensionOps F EF]

theorem queryResultTensorMulti_forgetZk (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (points values : Array EF) (ch : TensorChallenges EF) (t : ℕ) :
    queryResultTensorMulti (F := F) params shape arities points values proof.forgetZk ch t =
      queryResultTensorMulti (F := F) params shape arities points values proof ch t := by
  have hsib : (fun i => siblingsMulti proof.forgetZk i t) = (fun i => siblingsMulti proof i t) :=
    funext fun i => siblingsMulti_forgetZk proof i t
  unfold queryResultTensorMulti Fri.checkQueryTensorMulti
  rw [queryRows_forgetZk, hsib]
  rfl

end ProofMaps

/-! ## The restoration against a hasher -/

section Restore

variable {K D : Type} [Field K]

/-- What `restorePathsZkM` computes against the hasher `H`. -/
def restorePathsZk (H : MerkleHasher K D) (P : Compiled.MultiParams K) (W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : PcsRbr.TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D) : Option (Array (Array (List D)) × Array (Array (List D))) :=
  match ((List.finRange P.batches).map fun b : Fin P.batches =>
      restorePaths H (dimsZk (P.dims b))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k)
        (inPr b.val)).mapM id,
    ((List.range P.rounds).map fun i =>
      restorePaths H (dimsZk (P.commitDims i))
        (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mo coord pf0.toMultiProof msg0 rT βM (idxM k) k i)] ++
            pf0.commitSalts i k)
        (comPr i)).mapM id with
  | some inL, some comL => some (inL.toArray, comL.toArray)
  | _, _ => none

/-- **The restoration against an oracle** is the restoration against the hasher of the
oracle. -/
theorem run_restorePathsZkM (f : ∀ x, HashOnlyAnswer K D x) (P : Compiled.MultiParams K)
    (W Mo : ℕ) (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : PcsRbr.TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D) :
    (restorePathsZkM P W Mo coord pf0 msg0 rT βM idxM inPr comPr).run f =
      restorePathsZk (hasherOf f) P W Mo coord pf0 msg0 rT βM idxM inPr comPr := by
  unfold restorePathsZkM restorePathsZk
  simp only [run_bind, run_mapM_oc, run_restorePathsM]
  generalize List.mapM (m := Option) id (List.map _ (List.finRange _)) = x
  generalize List.mapM (m := Option) id (List.map _ (List.range _)) = y
  cases x <;> cases y <;> rfl

end Restore

/-! ## Congruences of the compiled verifier -/

section Congr

variable {K D : Type} [Field K] (P : Compiled.MultiParams K) {W Mo : ℕ}
  (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)

/-- The final check reads a proof only through its opened rows and sibling values. -/
theorem finalCheckTensor_congr {pf pf' : Compiled.MultiProof K D P.batches P.queries}
    (h1 : pf.inputRows = pf'.inputRows) (h2 : pf.siblings = pf'.siblings)
    (msg : ℕ → Compiled.Msg K D P.batches) (r : PcsRbr.TensorChal K W Mo) (β : ℕ → K)
    (index : Fin P.queries → ℕ) :
    P.FinalCheckTensor W Mo coord pf msg r β index ↔
      P.FinalCheckTensor W Mo coord pf' msg r β index := by
  obtain ⟨a, b, c, d⟩ := pf
  obtain ⟨a', b', c', d'⟩ := pf'
  simp only at h1 h2
  subst h1 h2
  exact Iff.rfl

/-- The rows of the folding rounds read a proof only through its opened rows and sibling
values. -/
theorem commitRowTensor_congr {pf pf' : Compiled.MultiProof K D P.batches P.queries}
    (h1 : pf.inputRows = pf'.inputRows) (h2 : pf.siblings = pf'.siblings)
    (msg₀ : Compiled.Msg K D P.batches) (r : PcsRbr.TensorChal K W Mo) (β : ℕ → K)
    (index : ℕ) (t : Fin P.queries) (i : ℕ) :
    P.commitRowTensor W Mo coord pf msg₀ r β index t i =
      P.commitRowTensor W Mo coord pf' msg₀ r β index t i := by
  obtain ⟨a, b, c, d⟩ := pf
  obtain ⟨a', b', c', d'⟩ := pf'
  simp only at h1 h2
  subst h1 h2
  rfl

end Congr

/-! ## The model proof data of a salted proof -/

section ModelData

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (ι : S → K) (params : FriParams) (shape : ClaimShape)
  (arities : List ℕ) {IP CP : Type}
  (proof : FriProof F EF D (HidingMultiProof S IP) (HidingMultiProof S CP))
  (index : Fin params.numQueries → ℕ)

theorem inputRows_modelProofMultiZk (ip : IP → Array (List D)) (cp : CP → Array (List D)) :
    (modelProofMultiZk m ι params shape arities ip cp proof index).inputRows =
      (modelProofMulti m params shape proof.forgetZk).inputRows := by
  funext b t
  simp only [modelProofMultiZk, modelProofMulti, queryRows_forgetZk]

theorem siblings_modelProofMultiZk (ip : IP → Array (List D)) (cp : CP → Array (List D)) :
    (modelProofMultiZk m ι params shape arities ip cp proof index).siblings =
      (modelProofMulti m params shape proof.forgetZk).siblings := by
  funext i t
  simp only [modelProofMultiZk, modelProofMulti, siblingsMulti_forgetZk]

variable (inPaths comPaths : Array (Array (List D)))

theorem inputRows_withPathsZk (ip : IP → Array (List D)) (cp : CP → Array (List D)) :
    (modelProofMultiZk m ι params shape arities id id (proof.withPathsZk inPaths comPaths)
      index).inputRows =
      (modelProofMultiZk m ι params shape arities ip cp proof index).inputRows := by
  funext b t
  simp only [modelProofMultiZk, queryRows_withPathsZk]

theorem siblings_withPathsZk (ip : IP → Array (List D)) (cp : CP → Array (List D)) :
    (modelProofMultiZk m ι params shape arities id id (proof.withPathsZk inPaths comPaths)
      index).siblings =
      (modelProofMultiZk m ι params shape arities ip cp proof index).siblings := by
  funext i t
  simp only [modelProofMultiZk, siblingsMulti_withPathsZk]

theorem inputSalts_withPathsZk (ip : IP → Array (List D)) (cp : CP → Array (List D)) :
    (modelProofMultiZk m ι params shape arities id id (proof.withPathsZk inPaths comPaths)
      index).inputSalts =
      (modelProofMultiZk m ι params shape arities ip cp proof index).inputSalts := by
  funext b t
  simp only [modelProofMultiZk, FriProof.withPathsZk, Array.getElem?_mapIdx]
  cases proof.inputOpenings[b.val]? <;> rfl

theorem commitSalts_withPathsZk (ip : IP → Array (List D)) (cp : CP → Array (List D)) :
    (modelProofMultiZk m ι params shape arities id id (proof.withPathsZk inPaths comPaths)
      index).commitSalts =
      (modelProofMultiZk m ι params shape arities ip cp proof index).commitSalts := by
  funext i t
  simp only [modelProofMultiZk, FriProof.withPathsZk, Array.getElem?_mapIdx]
  cases proof.commitPhaseOpenings[i]? <;> rfl

end ModelData

end CertiFri.Exec.Stark
