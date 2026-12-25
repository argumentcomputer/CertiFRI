import CryptixProofs.CertiFRI.Exec.Stark.HidingRun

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
  `modelChecksTensorMultiZk P sw … H (modelProofMultiZk … (proof.withPathsZk inPaths comPaths) …) …
  = true`.

Together with `run_restorePathsZkM` and `run_verifyWithTensorZk`, the computation
`restorePathsZkM` then `verifyWithTensorZk` of the experiments
(`shardCompTensorMultiPrunedSpongeZk`) returns `true` against the oracle; its queries are bounded
by `queryBound_restorePathsZkM` and `queryBound_verifyWithTensorZk`, `2 * P.verifierQueries` in
all, the bound of the non-hiding chain: the salt matrices do not change the height of a tree.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO
  OracleComp
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer)

/-! ## Proofs with paths, and forgetting the openings -/

section ProofMaps

variable {F EF D S : Type}

/-- A salted opening proof with its pruned paths replaced by per-query paths, keeping the
salts. -/
def _root_.Cryptix.CertiFRI.FriProof.withPathsZk {IP CP : Type}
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

theorem _root_.Cryptix.CertiFRI.Stark.Proof.withPathsZk_openingProof
    (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D)) (HidingMultiProof S (PrunedPaths D)))
    (inPaths comPaths : Array (Array (List D))) :
    (proof.withPathsZk inPaths comPaths).openingProof =
      proof.openingProof.withPathsZk inPaths comPaths := rfl

/-- The opening proof with the salted openings forgotten. -/
def _root_.Cryptix.CertiFRI.FriProof.forgetZk {IP CP : Type}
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
def restorePathsZk (H : MerkleHasher K D) (P : Compiled.MultiParams K) (sw W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : PcsRbr.TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D) : Option (Array (Array (List D)) × Array (Array (List D))) :=
  match ((List.finRange P.batches).map fun b : Fin P.batches =>
      restorePaths H (dimsZk sw (P.dims b))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k)
        (inPr b.val)).mapM id,
    ((List.range P.rounds).map fun i =>
      restorePaths H (dimsZk sw (P.commitDims i))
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
    (sw W Mo : ℕ) (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : PcsRbr.TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D) :
    (restorePathsZkM P sw W Mo coord pf0 msg0 rT βM idxM inPr comPr).run f =
      restorePathsZk (hasherOf f) P sw W Mo coord pf0 msg0 rT βM idxM inPr comPr := by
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
  [Field K] (m : FieldModel F EF K) {sw : ℕ} (ι : S → Vector K sw) (params : FriParams) (shape : ClaimShape)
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

/-! ## The run lemma -/

section Run

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  (m : FieldModel F EF K) {sw : ℕ} (ι : S → Vector K sw) (params : FriParams) (shape : ClaimShape)
  (arities : List ℕ) (wf : WellFormed m params shape)
  (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D] in
private theorem extsIn_messagesMulti_lastZk {commitments : Array D} {points values : Array EF}
    {InputProof CommitProof : Type} (proof : FriProof F EF D InputProof CommitProof) :
    extsIn m (messagesMulti params arities commitments points values proof (arities.length + 1)) =
      proof.finalPoly.toList.map m.ext.toModel := by
  have hbase : extsIn m (arities.map fun a => (Observation.base (fieldOfNat (F := F) a) :
      Observation F EF D)) = [] := by
    induction arities with
    | nil => rfl
    | cons a as ih => simp [extsIn]
  have hnot : ¬ (arities.length + 1 ≤ arities.length) := by omega
  simp only [messagesMulti, Nat.succ_ne_zero, ↓reduceIte, hnot, Arith.extsIn_append,
    finalMessageMulti, Arith.extsIn_map_ext, hbase, List.append_nil]
  split <;> simp [extsIn]

omit [DecidableEq K] [DecidableEq D] in
/-- The final check of the compiled verifier, from the accepted query checks of an executable run
that agrees with the compiled messages and challenges. -/
theorem finalCheckTensor_of_queryResults {commitments : Array D} {points values : Array EF}
    {proof : FriProof F EF D (Array (List D)) (Array (List D))} {ch : TensorChallenges EF}
    {msg : ℕ → Compiled.Msg K D shape.length}
    {r : PcsRbr.TensorChal K (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)}
    {β : ℕ → K} {index : Fin params.numQueries → ℕ}
    (hshape : shapeOkMultiArity (F := F) arities params shape commitments points values proof = true)
    (hag : AgreesTensorMulti m params shape arities commitments points values proof ch msg r β index)
    (hok_all : ∀ t : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities points values proof ch t.val).ok =
        true) :
    (modelParamsMulti m params shape arities wf hpos hsum).FinalCheckTensor (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) (tensorCoordMulti params shape arities)
      (modelProofMulti m params shape proof) msg r β index := by
  let P := modelParamsMulti m params shape arities wf hpos hsum
  have hwidths_all : ∀ t : Fin params.numQueries, ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t.val) o.batch o.matrix).size = o.width := fun t o ho => by
    have hq := hok_all t
    simp only [queryResultTensorMulti, checkQueryTensorMulti, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq] at hq
    exact hq.1.1.1 o ho
  intro t
  have hq := hok_all t
  simp only [queryResultTensorMulti, checkQueryTensorMulti, Bool.and_eq_true] at hq
  have hfeq := (m.ext.beq_iff _ _).mp hq.2
  have hchain := (toModel_foldChainMulti m params shape arities wf hpos hsum hshape hag
    t (index t) (hwidths_all t) arities.length le_rfl).1
  have hdp : m.base.toModel (domainPoint (F := F) (logMaxHeight params.logBlowup shape)
      arities.sum (ch.indices.getD t.val 0 >>> arities.sum)) =
      pointOfIndex P.ω P.n (P.n - arities.sum) (index t >>> arities.sum) := by
    rw [← hag.index t]
    exact toModel_domainPoint m params shape wf hsum (index t >>> arities.sum)
  have hfp_sz : proof.finalPoly.size = params.finalPolyLen := by
    simp only [shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hshape
    exact hshape.1.1.2
  have hcoeffs : ((msg (arities.length + 1)).finalCoeffs.take P.finalDegree) =
      proof.finalPoly.toList.map m.ext.toModel := by
    rw [hag.msg (arities.length + 1) le_rfl]
    simp only [viewMulti, extsIn_messagesMulti_lastZk]
    exact List.take_of_length_le (by simp [P, modelParamsMulti, hfp_sz])
  have hlhs : P.foldedTensor (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
      (tensorCoordMulti params shape arities) (modelProofMulti m params shape proof)
      (msg 0) r β (index t) t P.rounds =
      m.ext.toModel (foldChainMulti (F := F) (logMaxHeight params.logBlowup shape) arities
        (reducedOpeningsTensorMulti (F := F) (logMaxHeight params.logBlowup shape) arities
          (levelOpeningsMultiOf params shape arities) ch.schedule points values
          (queryRows proof t.val) (ch.indices.getD t.val 0))
        (fun k => siblingsMulti proof k t.val) ch.betas (ch.indices.getD t.val 0)
        arities.length).1 := by
    rw [← hag.index t]
    exact hchain.symm
  have hsum_ar : P.arities.sum = arities.sum := rfl
  show P.foldedTensor (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
      (tensorCoordMulti params shape arities) (modelProofMulti m params shape proof)
      (msg 0) r β (index t) t P.rounds =
    Compiled.hornerEval ((msg (P.rounds + 1)).finalCoeffs.take P.finalDegree)
      (pointOfIndex P.ω P.n (P.n - P.arities.sum) (index t >>> P.arities.sum))
  rw [hlhs, hfeq, m.ext.horner_eq_eval, m.embed, hsum_ar, hdp, ← Compiled.hornerEval_eq_eval,
    ← hcoeffs]
  rfl

omit [DecidableEq K] in
/-- **A salted input batch of an accepted run, as a plain opening over `K`.** -/
theorem inputOpenZk_of_inputChecks (H : MerkleHasher K D) {coms : Array D}
    {pts vals : Array EF}
    {proof : FriProof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))} {ch : TensorChallenges EF}
    {msg : ℕ → Compiled.Msg K D shape.length}
    {r : PcsRbr.TensorChal K (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)}
    {β : ℕ → K} {index : Fin params.numQueries → ℕ}
    (hag : AgreesTensorMulti m params shape arities coms pts vals proof ch msg r β index)
    (hin : inputChecks (hidingMmcs (prunedMmcs (inputHasherZk m ι H))) params shape coms
      proof.inputOpenings ch.indices = true)
    (b : Fin shape.length) :
    let P := modelParamsMulti m params shape arities wf hpos hsum
    let pf0 := modelProofMultiZk m ι params shape arities (fun _ => #[]) (fun _ => #[]) proof index
    ∃ (root : D) (o : BatchOpening F (HidingMultiProof S (PrunedPaths D)))
      (paths : Array (List D)),
      coms[b.val]? = some root ∧ proof.inputOpenings[b.val]? = some o ∧
      (∀ t, (pf0.inputRows b t).size = (P.dims b).size) ∧
      restorePaths H (dimsZk sw (P.dims b))
          (Array.ofFn fun k : Fin P.queries =>
            index k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
          (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k)
          o.openingProof.pruned = some paths ∧
      Merkle.verifyOpenings H root (dimsZk sw (P.dims b))
          (Array.ofFn fun k : Fin P.queries =>
            index k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
          (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k) paths = true := by
  intro P pf0
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hin
  have hb := hin b.val b.isLt
  split at hb
  · next root o hroot ho =>
    obtain ⟨hsz, hrows, paths, hrest, hver⟩ := hidingMmcs_prunedMmcs_map m.base.toModel ι H hb
    have ho' : proof.inputOpenings[b.val]? =
        some (o : BatchOpening F (HidingMultiProof S (PrunedPaths D))) := ho
    have hI : (Array.ofFn (n := params.numQueries) fun t => ch.indices.getD t.val 0 >>>
        (logMaxHeight params.logBlowup shape -
          Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b.val [])).toList)) =
        inputIndicesZk params shape index b.val := by
      unfold inputIndicesZk; congr 1; funext k; rw [hag.index k]
    rw [hI] at hsz hrest hver
    have hq : ∀ k, (queryRows proof k).getD b.val #[] = o.openedValues.getD k #[] := fun k => by
      unfold queryRows; rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho']; rfl
    have hszq : o.openedValues.size = params.numQueries := by rw [hsz]; simp [inputIndicesZk]
    have hrowsEq : extRowsMap m.base.toModel ι (batchDims params.logBlowup (shape.getD b.val []))
        o.openingProof.salts (inputIndicesZk params shape index b.val) o.openedValues =
        Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k := by
      refine Array.ext (by simp [extRowsMap, hszq]) fun k h1 h2 => ?_
      have hk : k < params.numQueries := by simpa using h2
      have hko : k < o.openedValues.size := by omega
      simp only [extRowsMap, Array.getElem_mapIdx, Array.getElem_ofFn, pf0, modelProofMultiZk, hq,
        ho']
      congr 2
      simp [Array.getD_eq_getD_getElem?, hko]
    refine ⟨root, o, paths, hroot, ho, fun t => ?_, ?_, ?_⟩
    · have ht : t.val < o.openedValues.size := by have := t.isLt; omega
      simp only [pf0, modelProofMultiZk, hq, Array.size_map]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
      exact hrows _ (Array.getElem_mem ht)
    · rw [← hrowsEq]; exact hrest
    · rw [← hrowsEq]; exact hver
  · exact absurd hb (by simp)

omit [DecidableEq K] in
/-- **A salted folding round of an accepted run, as a plain opening over `K`.** -/
theorem commitOpenZk_of_commitChecks (H : MerkleHasher K D) {coms : Array D}
    {pts vals : Array EF}
    {proof : FriProof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))} {ch : TensorChallenges EF}
    {msg : ℕ → Compiled.Msg K D shape.length}
    {r : PcsRbr.TensorChal K (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)}
    {β : ℕ → K} {index : Fin params.numQueries → ℕ}
    (hshape : shapeOkMultiArity (F := F) arities params shape coms pts vals proof = true)
    (hag : AgreesTensorMulti m params shape arities coms pts vals proof ch msg r β index)
    (hok_all : ∀ t : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities pts vals proof ch t.val).ok = true)
    (hcom : commitChecksMulti (hidingMmcs (prunedMmcs (friHasherZk m ι H))) params.numQueries
      (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
      proof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun t : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities pts vals proof ch t.val).map
          (·.rows)) = true)
    {i : ℕ} (hi : i < arities.length) :
    let P := modelParamsMulti m params shape arities wf hpos hsum
    let pf0 := modelProofMultiZk m ι params shape arities (fun _ => #[]) (fun _ => #[]) proof index
    ∃ (root : D) (o : CommitPhaseStep EF (HidingMultiProof S (PrunedPaths D)))
      (paths : Array (List D)),
      proof.commitPhaseCommits[i]? = some root ∧ proof.commitPhaseOpenings[i]? = some o ∧
      restorePaths H (dimsZk sw (P.commitDims i))
          (Array.ofFn fun k : Fin P.queries => index k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor (maxWidth shape)
                (maxOpeningsPerHeight params.logBlowup shape) (tensorCoordMulti params shape arities)
                pf0.toMultiProof (msg 0) r β (index k) k i)] ++ pf0.commitSalts i k)
          o.openingProof.pruned = some paths ∧
      Merkle.verifyOpenings H root (dimsZk sw (P.commitDims i))
          (Array.ofFn fun k : Fin P.queries => index k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor (maxWidth shape)
                (maxOpeningsPerHeight params.logBlowup shape) (tensorCoordMulti params shape arities)
                pf0.toMultiProof (msg 0) r β (index k) k i)] ++ pf0.commitSalts i k)
          paths = true := by
  intro P pf0
  simp only [Fri.commitChecksMulti, List.all_eq_true, List.mem_range] at hcom
  have hci := hcom i hi
  split at hci
  · next root o hroot ho =>
    have ho' : proof.commitPhaseOpenings[i]? =
        some (o : CommitPhaseStep EF (HidingMultiProof S (PrunedPaths D))) := ho
    have hg : ∀ e : EF,
        ((ExtensionOps.toBasis (F := F) e).map m.base.toModel).size = m.leafWidth := fun e => by
      rw [← m.leafEnc_ext, m.leafEnc_size]
    obtain ⟨-, -, paths, hrest, hver⟩ := hidingMmcs_prunedMmcs_flatMap
      (fun e => (ExtensionOps.toBasis (F := F) e).map m.base.toModel) hg m.leafWidth_pos ι H hci
    have hC : (Array.ofFn (n := params.numQueries) fun t =>
        ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1)) =
        commitIndicesZk params arities index i := by
      unfold commitIndicesZk; congr 1; funext k; rw [hag.index k]
    have ha_eq : arities.getD i 1 = P.logArity i := by
      simp only [P, modelParamsMulti, Compiled.MultiParams.logArity, List.getD_eq_getElem _ _ hi]
    have hdims : #[Dimensions.mk (2 ^ arities.getD i 1)
        (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1))].map
          (scaleWidth m.leafWidth) = P.commitDims i := by
      rw [ha_eq]
      simp only [List.map_toArray, List.map_cons, List.map_nil, scaleWidth]
      rfl
    rw [hC, hdims] at hrest hver
    have hfs' : shapeOkMultiArity (F := F) arities params shape coms pts vals proof.forgetZk = true := by
      rw [shapeOkMultiArity_forgetZk]; exact hshape
    have hag' : AgreesTensorMulti m params shape arities coms pts vals proof.forgetZk ch msg r β index :=
      ⟨fun j hj => hag.msg j hj, hag.colSize, hag.openSize, hag.colWeights, hag.openWeights,
        hag.colChals, hag.openChals, hag.beta, hag.index⟩
    have hrowsEq : extRowsFlat (fun e => (ExtensionOps.toBasis (F := F) e).map m.base.toModel) ι
        (commitDimsExec params shape arities i) o.openingProof.salts
        (commitIndicesZk params arities index i)
        (Array.ofFn (n := params.numQueries) fun t =>
          #[(((Array.ofFn fun t : Fin params.numQueries =>
            queryResultTensorMulti (F := F) params shape arities pts vals proof ch t.val).map
              (·.rows)).getD t.val []).getD i #[]]) =
        Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor (maxWidth shape)
              (maxOpeningsPerHeight params.logBlowup shape) (tensorCoordMulti params shape arities)
              pf0.toMultiProof (msg 0) r β (index k) k i)] ++ pf0.commitSalts i k := by
      refine Array.ext (by simp only [extRowsFlat, Array.size_mapIdx, Array.size_ofFn]; rfl) fun k h1 h2 => ?_
      have hk : k < params.numQueries := by simp only [Array.size_ofFn] at h2; exact h2
      have hqr := rows_queryResultTensorMulti m params shape arities wf hpos hsum hfs' hag'
        ⟨k, hk⟩ (by rw [queryResultTensorMulti_forgetZk]; exact hok_all ⟨k, hk⟩) hi
      rw [queryResultTensorMulti_forgetZk] at hqr
      have hqr2 := hqr.trans (commitRowTensor_congr P (tensorCoordMulti params shape arities)
        (inputRows_modelProofMultiZk m ι params shape arities proof index (fun _ => #[])
          (fun _ => #[])).symm
        (siblings_modelProofMultiZk m ι params shape arities proof index (fun _ => #[])
          (fun _ => #[])).symm (msg 0) r β (index ⟨k, hk⟩) ⟨k, hk⟩ i)
      have hflat : ∀ row : Array EF,
          row.flatMap (fun e => (ExtensionOps.toBasis (F := F) e).map m.base.toModel) =
            Compiled.encRow m.leafEnc (row.map m.ext.toModel) := fun row => by
        rw [← m.flatMap_toBasis]
        apply Array.toList_inj.mp
        simp [List.map_flatMap]
      simp only [extRowsFlat, Array.getElem_mapIdx, Array.getElem_ofFn, Array.map_singleton,
        hflat, Exec.Checks.getD_map_ofFn]
      simp only [pf0, modelProofMultiZk, ho', commitDimsExec]
      erw [hqr2]
      rfl
    refine ⟨root, o, paths, hroot, ho, ?_, ?_⟩
    · rw [← hrowsEq]; exact hrest
    · rw [← hrowsEq]; exact hver
  · exact absurd hci (by simp)

end Run

end Cryptix.CertiFRI.Exec.Stark
