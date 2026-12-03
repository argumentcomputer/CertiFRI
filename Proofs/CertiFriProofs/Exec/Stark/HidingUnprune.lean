import CertiFriProofs.Exec.Stark.HidingRunTensor

/-!
# Unpruning an accepted hiding check

An accepted hiding check with salted pruned openings restores, on the hash queries of the
oracle, explicit paths at the salted dimensions, and with them the compiled salted verifier
accepts.

## Main results

* `restoreVerifyZk_of_verifyWithTensorMulti_pruned`: **the run lemma of the salted opening
  protocol.** If `verifyWithTensorMulti` accepts with `hidingMmcs (prunedMmcs (inputHasherZk m ι H))`
  and `hidingMmcs (prunedMmcs (friHasherZk m ι H))`, for a shape-checked proof whose run agrees with
  the compiled messages and challenges, then `ch.powOk`, the restoration `restorePathsZk H …` at
  the salted dimensions gives paths `(inPaths, comPaths)`, and the compiled salted verifier
  accepts the proof with these paths: `modelChecksTensorMultiZk … H … = true`.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO OracleComp
open CertiFri.Exec.Transcript (answer)
open CertiFri.Sponge (HashOnlyAnswer mapHashToSponge)

private theorem mapM_id_eq_some_of_forallZ {α : Type*} (l : List (Option α)) (r : List α)
    (hlen : l.length = r.length)
    (h : ∀ i (hi : i < r.length), l[i]'(hlen ▸ hi) = some r[i]) :
    l.mapM id = some r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons a as ih =>
    cases r with
    | nil => cases hlen
    | cons b bs =>
      have h0 : a = some b := h 0 (Nat.zero_lt_succ _)
      subst h0
      have htail := ih bs (Nat.succ.inj hlen) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some, htail,
        Option.pure_def]

/-! ## The run lemma of the salted opening protocol -/
/-! ## Assembling the restoration and the compiled checks -/

section Generic

variable {K D : Type} [Field K] [DecidableEq K] [DecidableEq D] {sw : ℕ}

omit [DecidableEq K] [DecidableEq D] in
/-- **The restoration succeeds when every input batch and every folding round restores.** -/
theorem restorePathsZk_eq_some (H : MerkleHasher K D) (P : Compiled.MultiParams K) (W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : PcsRbr.TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D)
    (hin : ∀ b : Fin P.batches, ∃ p, restorePaths H (dimsZk sw (P.dims b))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k)
        (inPr b.val) = some p)
    (hcom : ∀ i < P.rounds, ∃ p, restorePaths H (dimsZk sw (P.commitDims i))
        (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mo coord pf0.toMultiProof msg0 rT βM (idxM k) k i)] ++
            pf0.commitSalts i k)
        (comPr i) = some p) :
    ∃ inPaths comPaths : Array (Array (List D)),
      restorePathsZk H P sw W Mo coord pf0 msg0 rT βM idxM inPr comPr = some (inPaths, comPaths) ∧
      (∀ b : Fin P.batches, restorePaths H (dimsZk sw (P.dims b))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k)
        (inPr b.val) = some (inPaths.getD b.val #[])) ∧
      (∀ i < P.rounds, restorePaths H (dimsZk sw (P.commitDims i))
        (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mo coord pf0.toMultiProof msg0 rT βM (idxM k) k i)] ++
            pf0.commitSalts i k)
        (comPr i) = some (comPaths.getD i #[])) := by
  let inOpt (b : Fin P.batches) := restorePaths H (dimsZk sw (P.dims b))
    (Array.ofFn fun k : Fin P.queries => idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
    (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k) (inPr b.val)
  let comOpt (i : ℕ) := restorePaths H (dimsZk sw (P.commitDims i))
    (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
    (Array.ofFn fun k : Fin P.queries =>
      #[P.encRow (P.commitRowTensor W Mo coord pf0.toMultiProof msg0 rT βM (idxM k) k i)] ++
        pf0.commitSalts i k) (comPr i)
  let inPaths : Array (Array (List D)) := Array.ofFn fun b : Fin P.batches => (inOpt b).getD #[]
  let comPaths : Array (Array (List D)) :=
    Array.ofFn fun i : Fin P.rounds => (comOpt i.val).getD #[]
  have hinGet : ∀ b : Fin P.batches, inOpt b = some (inPaths.getD b.val #[]) := fun b => by
    obtain ⟨p, hp⟩ := hin b
    simp [inPaths, Array.getD_eq_getD_getElem?, inOpt, hp]
  have hcomGet : ∀ i < P.rounds, comOpt i = some (comPaths.getD i #[]) := fun i hi => by
    obtain ⟨p, hp⟩ := hcom i hi
    simp [comPaths, Array.getD_eq_getD_getElem?, hi, comOpt, hp]
  refine ⟨inPaths, comPaths, ?_, hinGet, hcomGet⟩
  have hinL : ((List.finRange P.batches).map inOpt).mapM id = some inPaths.toList := by
    refine mapM_id_eq_some_of_forallZ _ inPaths.toList (by simp [inPaths]) fun i hi => ?_
    have hi' : i < P.batches := by simpa [inPaths] using hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hinGet ⟨i, hi'⟩]
    simp [inPaths, Array.getD_eq_getD_getElem?, hi']
  have hcomL : ((List.range P.rounds).map comOpt).mapM id = some comPaths.toList := by
    refine mapM_id_eq_some_of_forallZ _ comPaths.toList (by simp [comPaths]) fun i hi => ?_
    have hi' : i < P.rounds := by simpa [comPaths] using hi
    simp only [List.getElem_map, List.getElem_range]
    rw [hcomGet i hi']
    simp [comPaths, Array.getD_eq_getD_getElem?, hi']
  show (match ((List.finRange P.batches).map inOpt).mapM id,
      ((List.range P.rounds).map comOpt).mapM id with
    | some inL, some comL => some (inL.toArray, comL.toArray)
    | _, _ => none) = _
  rw [hinL, hcomL]

/-- **The compiled salted verifier accepts when each of its checks passes.** -/
theorem modelChecksTensorMultiZk_of (P : Compiled.MultiParams K) (W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W) (H : MerkleHasher K D)
    (pf : MultiProofZk K D P.batches P.queries) (msg : ℕ → Compiled.Msg K D P.batches)
    (r : PcsRbr.TensorChal K W Mo) (β : ℕ → K) (index : Fin P.queries → ℕ)
    (hin : ∀ b : Fin P.batches, Merkle.verifyOpenings H ((msg 0).inputRoots b) (dimsZk sw (P.dims b))
        (Array.ofFn fun t => index t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun t => pf.inputRows b t ++ pf.inputSalts b t)
        (Array.ofFn (pf.inputPaths b)) = true)
    (rows : Fin P.batches → Fin P.queries → Array (Array K)) (hR : pf.inputRows = rows)
    (hs : ∀ b t, (rows b t).size = (P.dims b).size) (hf : P.FinalCheckTensor W Mo coord pf.toMultiProof msg r β index)
    (hc : ∀ i < P.rounds, Merkle.verifyOpenings H (msg (i + 1)).commitRoot
        (dimsZk sw (P.commitDims i))
        (Array.ofFn fun t => index t >>> P.cum (i + 1))
        (Array.ofFn fun t =>
          #[P.encRow (P.commitRowTensor W Mo coord pf.toMultiProof (msg 0) r β (index t) t i)] ++
            pf.commitSalts i t)
        (Array.ofFn (pf.commitPaths i)) = true) :
    modelChecksTensorMultiZk P sw W Mo coord H pf msg r β index = true := by
  unfold modelChecksTensorMultiZk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_finRange, true_implies]
  exact ⟨⟨⟨hin, fun b t => by rw [hR]; exact hs b t⟩, hf⟩, hc⟩

end Generic


section Run

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  (m : FieldModel F EF K) {sw : ℕ} (ι : S → Vector K sw) (params : FriParams) (shape : ClaimShape)
  (arities : List ℕ) (wf : WellFormed m params shape)
  (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)

set_option maxHeartbeats 1000000 in
/-- **The run lemma of the salted opening protocol.** -/
theorem restoreVerifyZk_of_verifyWithTensorMulti_pruned (H : MerkleHasher K D) {coms : Array D}
    {pts vals : Array EF}
    {proof : FriProof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))} {ch : TensorChallenges EF}
    {msg : ℕ → Compiled.Msg K D shape.length}
    {r : PcsRbr.TensorChal K (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)}
    {β : ℕ → K} {index : Fin params.numQueries → ℕ}
    (hshape : shapeOkMultiArity (F := F) arities params shape coms pts vals proof = true)
    (hag : AgreesTensorMulti m params shape arities coms pts vals proof ch msg r β index)
    (h : verifyWithTensorMulti (hidingMmcs (prunedMmcs (inputHasherZk m ι H)))
      (hidingMmcs (prunedMmcs (friHasherZk m ι H))) params shape arities coms pts vals proof ch =
        true) :
    ch.powOk = true ∧ ∃ inPaths comPaths : Array (Array (List D)),
      restorePathsZk H (modelParamsMulti m params shape arities wf hpos hsum) sw (maxWidth shape)
          (maxOpeningsPerHeight params.logBlowup shape) (tensorCoordMulti params shape arities)
          (modelProofMultiZk m ι params shape arities (fun _ => #[]) (fun _ => #[]) proof index)
          (msg 0) r β index (prunedInputZk proof ⟨#[]⟩) (prunedCommitZk proof ⟨#[]⟩) =
        some (inPaths, comPaths) ∧
      modelChecksTensorMultiZk (modelParamsMulti m params shape arities wf hpos hsum) sw
          (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
          (tensorCoordMulti params shape arities) H
          (modelProofMultiZk m ι params shape arities id id (proof.withPathsZk inPaths comPaths)
            index) msg r β index = true := by
  let pf0 := modelProofMultiZk m ι params shape arities (fun _ => #[]) (fun _ => #[]) proof index
  have h' : (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun t =>
        decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (hidingMmcs (prunedMmcs (inputHasherZk m ι H))) params shape coms
        proof.inputOpenings ch.indices
      && (Array.ofFn fun t : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities pts vals proof ch t.val).all (·.ok)
      && commitChecksMulti (hidingMmcs (prunedMmcs (friHasherZk m ι H))) params.numQueries
        (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
        proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun t : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities pts vals proof ch t.val).map
            (·.rows))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨hpowB, -⟩, -⟩, hinP⟩, hqOk⟩, hcomP⟩ := h'
  have hok_all : ∀ t : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities pts vals proof ch t.val).ok = true :=
    fun t => by
      have := Array.all_eq_true.mp hqOk t.val (by rw [Array.size_ofFn]; exact t.isLt)
      simpa using this
  have hinEach := fun b => inputOpenZk_of_inputChecks m ι params shape arities wf hpos hsum H hag
    hinP b
  have hcomEach := fun i (hi : i < arities.length) =>
    commitOpenZk_of_commitChecks m ι params shape arities wf hpos hsum H hshape hag hok_all hcomP hi
  obtain ⟨inPaths, comPaths, hrestore, hinGet, hcomGet⟩ := restorePathsZk_eq_some H
    (modelParamsMulti m params shape arities wf hpos hsum) (maxWidth shape)
    (maxOpeningsPerHeight params.logBlowup shape) (tensorCoordMulti params shape arities)
    pf0 (msg 0) r β index (prunedInputZk proof ⟨#[]⟩) (prunedCommitZk proof ⟨#[]⟩)
    (fun b => by
      obtain ⟨root, o, paths, hroot, ho, hsz, hrest, hver⟩ := hinEach b
      have hpr : prunedInputZk proof ⟨#[]⟩ b.val = o.openingProof.pruned := by
        simp only [prunedInputZk]; rw [ho]
      exact ⟨paths, by rw [hpr]; exact hrest⟩)
    (fun i hi => by
      obtain ⟨root, o, paths, hroot, ho, hrest, hver⟩ := hcomEach i hi
      have hpr : prunedCommitZk proof ⟨#[]⟩ i = o.openingProof.pruned := by
        simp only [prunedCommitZk]; rw [ho]
      exact ⟨paths, by rw [hpr]; exact hrest⟩)
  refine ⟨hpowB, inPaths, comPaths, hrestore, ?_⟩
  have hR := inputRows_withPathsZk m ι params shape arities proof index inPaths comPaths
    (fun _ => #[]) (fun _ => #[])
  have hS := inputSalts_withPathsZk m ι params shape arities proof index inPaths comPaths
    (fun _ => #[]) (fun _ => #[])
  have hCS := commitSalts_withPathsZk m ι params shape arities proof index inPaths comPaths
    (fun _ => #[]) (fun _ => #[])
  have hSib := siblings_withPathsZk m ι params shape arities proof index inPaths comPaths
    (fun _ => #[]) (fun _ => #[])
  have hfs' : shapeOkMultiArity (F := F) arities params shape coms pts vals proof.forgetZk =
      true := by rw [shapeOkMultiArity_forgetZk]; exact hshape
  have hag' : AgreesTensorMulti m params shape arities coms pts vals proof.forgetZk ch msg r β
      index :=
    ⟨fun j hj => hag.msg j hj, hag.colSize, hag.openSize, hag.colWeights, hag.openWeights,
      hag.colChals, hag.openChals, hag.beta, hag.index⟩
  refine modelChecksTensorMultiZk_of _ _ _ _ _ _ _ _ _ _ ?_ pf0.inputRows hR ?_ ?_ ?_
  · intro b
    obtain ⟨root, o, paths, hroot, ho, -, hrest, hver⟩ := hinEach b
    have hpr : prunedInputZk proof ⟨#[]⟩ b.val = o.openingProof.pruned := by
      simp only [prunedInputZk]; rw [ho]
    have hget : inPaths.getD b.val #[] = paths := by
      have := hinGet b
      rw [hpr] at this
      exact Option.some.inj (this.symm.trans hrest)
    obtain ⟨-, hpsz⟩ := Exec.Checks.size_of_verifyOpenings hver
    rw [Array.size_ofFn] at hpsz
    have hroot' : (msg 0).inputRoots b = root := by
      rw [hag.msg 0 (Nat.zero_le _)]
      simp only [viewMulti, messagesMulti, ↓reduceIte, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hpaths : Array.ofFn ((modelProofMultiZk m ι params shape arities id id
        (proof.withPathsZk inPaths comPaths) index).inputPaths b) = paths := by
      refine Array.ext (by simp only [Array.size_ofFn, hpsz]; rfl) fun t h1 h2 => ?_
      have ho' : (proof.withPathsZk inPaths comPaths).inputOpenings[b.val]? =
          some (BatchOpening.mk o.openedValues ⟨o.openingProof.salts, inPaths.getD b.val #[]⟩) := by
        simp only [FriProof.withPathsZk, Array.getElem?_mapIdx, ho, Option.map_some]
      simp only [Array.getElem_ofFn, modelProofMultiZk, ho', id, hget,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    convert hver using 2 <;> first | exact hroot' | exact hpaths | rfl | (simp only [hR, hS]; done) | (simp only [hR, hS]; rfl)
  · intro b t
    obtain ⟨-, -, -, -, -, hsz, -, -⟩ := hinEach b
    exact hsz t
  · have hfin := finalCheckTensor_of_queryResults m params shape arities wf hpos hsum hfs' hag'
      fun t => by rw [queryResultTensorMulti_forgetZk]; exact hok_all t
    exact (finalCheckTensor_congr (modelParamsMulti m params shape arities wf hpos hsum)
      (tensorCoordMulti params shape arities)
      (hR.trans (inputRows_modelProofMultiZk m ι params shape arities proof index
        (fun _ => #[]) (fun _ => #[])))
      (hSib.trans (siblings_modelProofMultiZk m ι params shape arities proof index
        (fun _ => #[]) (fun _ => #[]))) msg r β index).mpr hfin
  · intro i hi
    obtain ⟨root, o, paths, hroot, ho, hrest, hver⟩ := hcomEach i hi
    have hi_lt : i < arities.length := hi
    have hpr : prunedCommitZk proof ⟨#[]⟩ i = o.openingProof.pruned := by
      simp only [prunedCommitZk]; rw [ho]
    have hget : comPaths.getD i #[] = paths := by
      have := hcomGet i hi
      rw [hpr] at this
      exact Option.some.inj (this.symm.trans hrest)
    obtain ⟨-, hpsz⟩ := Exec.Checks.size_of_verifyOpenings hver
    rw [Array.size_ofFn] at hpsz
    have hroot' : (msg (i + 1)).commitRoot = root := by
      rw [hag.msg (i + 1) (by omega)]
      simp [viewMulti, messagesMulti, hi_lt, digestsIn, hroot]
    have hpaths : Array.ofFn ((modelProofMultiZk m ι params shape arities id id
        (proof.withPathsZk inPaths comPaths) index).commitPaths i) = paths := by
      refine Array.ext (by simp only [Array.size_ofFn, hpsz]; rfl) fun t h1 h2 => ?_
      have ho' : (proof.withPathsZk inPaths comPaths).commitPhaseOpenings[i]? =
          some (CommitPhaseStep.mk o.logArity o.siblingValues
            ⟨o.openingProof.salts, comPaths.getD i #[]⟩) := by
        simp only [FriProof.withPathsZk, Array.getElem?_mapIdx, ho, Option.map_some]
      simp only [Array.getElem_ofFn, modelProofMultiZk, ho', id, hget,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    have hCR : ∀ k, (modelParamsMulti m params shape arities wf hpos hsum).commitRowTensor
        (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
        (tensorCoordMulti params shape arities)
        (modelProofMultiZk m ι params shape arities id id (proof.withPathsZk inPaths comPaths)
          index).toMultiProof (msg 0) r β (index k) k i =
        (modelParamsMulti m params shape arities wf hpos hsum).commitRowTensor
        (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
        (tensorCoordMulti params shape arities) pf0.toMultiProof (msg 0) r β (index k) k i :=
      fun k => commitRowTensor_congr _ _ hR hSib _ _ _ _ _ _
    convert hver using 2 <;> first | exact hroot' | exact hpaths | rfl | (simp only [hCS]; exact congrArg Array.ofFn (funext fun t => by rw [hCR t]))

end Run

/-! ## The transcript of a hiding check -/

section Transcript

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [Inhabited D] {fslots slots width : ℕ}

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] in
/-- The hiding shape has a column challenge: the randomizer has at least four columns. -/
theorem pos_tensorChallenges_hidingShape (sys : System F D) (d : ℕ) (prm : HidingParams)
    (hW : zkRandomizerWidthMin ≤ prm.randomizerWidth) (active : Array Bool)
    (logDegrees : Array ℕ) :
    0 < tensorNumChallenges (maxWidth (hidingShape sys d prm active logDegrees)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (hidingShape sys d prm active logDegrees)) := by
  have hmem : (⟨logDegrees.foldl max 0 + 1, prm.randomizerWidth, 1⟩ : MatrixShape) ∈
      (hidingShape sys d prm active logDegrees).flatten := by
    simp [hidingShape]
  have hw : 4 ≤ maxWidth (hidingShape sys d prm active logDegrees) := by
    have := le_foldr_max (List.mem_map.mpr ⟨_, hmem, rfl⟩ :
      prm.randomizerWidth ∈ (hidingShape sys d prm active logDegrees).flatten.map (·.width))
    unfold maxWidth
    have h4 : 4 ≤ prm.randomizerWidth := hW
    omega
  have h1 : 1 ≤ tensorNumChallenges (maxWidth (hidingShape sys d prm active logDegrees)) :=
    le_trans (by decide : 1 ≤ tensorNumChallenges 4) (tensorNumChallenges_mono hw)
  omega

omit [FieldOps EF] [TwoAdicOps F] [Inhabited D] in
private theorem exists_value_matrixOpeningZ (k : ℕ) (ζ : EF) {rows : Array (Array EF)} {w : ℕ}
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

omit [Inhabited D] in
/-- The opened values of a hiding proof that passes `shapeOkZk` are not empty: the randomizer is
opened at `ζ`. -/
theorem claimValues_openingClaimsZk_ne_nil {InputProof CommitProof : Type} (prm : HidingParams)
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (hshape : shapeOkZk prm sys proof = true) (ζ : EF) :
    (claimValues (openingClaimsZk sys proof ζ)).toList ≠ [] := by
  have hf := shapeZkFacts_of_shapeOkZk hshape
  have hW : 0 < prm.randomizerWidth := lt_of_lt_of_le (by decide) hf.randomizerWidth
  obtain ⟨po, hpo, x, hx⟩ := exists_value_matrixOpeningZ (maxLogTraceHeight proof + 1) ζ hW
    hf.randomizer
  refine List.ne_nil_of_mem (a := x) ?_
  simp only [claimValues, List.mem_flatMap]
  obtain ⟨c, hc, hm⟩ : ∃ c ∈ (openingClaimsZk sys proof ζ).toList,
      matrixOpening (maxLogTraceHeight proof + 1) [ζ]
        (proof.quotientOpened.getD (activeIndices proof.active).length #[]) ∈ c.matrices.toList := by
    simp only [openingClaimsZk, Array.toList_append]
    refine ⟨_, List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
    simp
  exact ⟨c, hc, _, hm, po, hpo, hx⟩

end Transcript

end CertiFri.Exec.Stark
