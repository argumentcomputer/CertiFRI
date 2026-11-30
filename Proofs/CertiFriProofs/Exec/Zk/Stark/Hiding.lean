import CertiFriProofs.Exec.Zk.Stark.Run

/-!
# Hiding commitments in the random-oracle model, and the `v6-zk` shard computation

The `v6-zk` commitments are `CertiFri.P3.hidingMmcs`: Merkle trees over the
augmented matrices (the committed matrices, then one width-one salt matrix per
height group), with pruned paths. In the random-oracle model their hasher is
the oracle on the entries read in the model field (`zkInputHasher`,
`zkFriHasher`): a value is read with the field model, a salt with any map
`saltK : Salt16 → K` (no property of `saltK` is used).

* `saltRowsZ`, `saltRowsK`, `augmentQuery_eq`, `augmentQuery_map`,
  `augmentRows_map`: the salt rows of a query, and the augmented rows as the
  opened rows followed by the salt rows.
* `FriProof.unhide`, `modelProofZk`, `comSaltRows`: the model proof of a hiding
  opening proof with restored per-query paths, whose opened values agree with
  `modelProofMulti ... proof.unhide` on every real matrix.
* `restoreShardPathsZkM`, `shardCompZk`: the oracle queries of verifying one
  `v6-zk` shard: the chain of challenges (`deriveA` on `nextMsgZk`), the
  restoration of the salted paths of every input batch and folding round, then
  the compiled verifier over hiding commitments
  (`Compiled.MultiParams.verifyWithTensorHiding`).
* `queryBound_shardCompZk`: at most `shardQueriesPruned sys twoAdicity` queries
  (the salt matrices do not make the trees taller).
* `verifyWithTensorHiding_of_hidingMmcs`: an accepting executable run of
  `verifyWithTensorMulti` over `hidingMmcs` restores the salted paths and
  makes `Compiled.MultiParams.verifyWithTensorHiding` run to `true`.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.P3.Hiding (augmentDims heights saltOf augmentQuery augmentAll augmentRows)
open CertiFri.P3.DomainSep (Salt16)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Hashers and salt rows -/

section Salts

/-- An entry of an augmented row, as an element of the model field. -/
def zkEntryK {T K : Type} (g : T → K) (saltK : Salt16 → K) : ZkEntry T → K
  | .val x => g x
  | .salt s => saltK s

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The hasher of the hiding trace commitments when the hash functions are `H`. -/
def zkInputHasher (m : FieldModel F EF K) (saltK : Salt16 → K) (H : MerkleHasher K D) :
    MerkleHasher (ZkEntry F) D :=
  ⟨fun xs => H.hashRows (xs.map (zkEntryK m.base.toModel saltK)), H.compress⟩

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The hasher of the hiding commitments of the folding rounds when the hash
functions are `H`. -/
def zkFriHasher (m : FieldModel F EF K) (saltK : Salt16 → K) (H : MerkleHasher K D) :
    MerkleHasher (ZkEntry EF) D :=
  ⟨fun xs => H.hashRows (xs.map (zkEntryK m.ext.toModel saltK)), H.compress⟩

/-- The salt rows of the query at `index` (`augmentQuery`). -/
def saltRowsZ (T : Type) (top : ℕ) (hs : List ℕ) (salts : Array (Array Salt16))
    (indices : Array ℕ) (index : ℕ) : Option (Array (Array (ZkEntry T))) :=
  hs.zipIdx.toArray.mapM fun (h, g) => do
    let s ← saltOf top salts indices g h index
    pure #[ZkEntry.salt s]

/-- The salt rows of the query at `index`, as rows of the model field (empty if
a salt is missing). -/
def saltRowsK {K : Type} (saltK : Salt16 → K) (top : ℕ) (hs : List ℕ)
    (salts : Array (Array Salt16)) (indices : Array ℕ) (index : ℕ) : Array (Array K) :=
  ((hs.zipIdx.toArray.mapM fun (h, g) => do
    let s ← saltOf top salts indices g h index
    pure #[saltK s]) : Option (Array (Array K))).getD #[]

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem list_mapM_option_map {α β γ : Type} (f : α → Option β) (φ : β → γ) :
    ∀ l : List α, l.mapM (fun x => (f x).map φ) = (l.mapM f).map (List.map φ)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons, list_mapM_option_map f φ xs]
    cases f x <;> cases xs.mapM f <;> rfl

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The salt rows in the model field are the image of the salt rows. -/
theorem saltRowsK_of_saltRowsZ {T : Type} (g : T → K) (saltK : Salt16 → K) {top : ℕ}
    {hs : List ℕ} {salts : Array (Array Salt16)} {indices : Array ℕ} {index : ℕ}
    {sr : Array (Array (ZkEntry T))} (h : saltRowsZ T top hs salts indices index = some sr) :
    saltRowsK saltK top hs salts indices index = sr.map (·.map (zkEntryK g saltK)) := by
  have hf : (fun (p : ℕ × ℕ) => (do
      let s ← saltOf top salts indices p.2 p.1 index
      pure #[saltK s] : Option (Array K))) =
      fun p => ((do
        let s ← saltOf top salts indices p.2 p.1 index
        pure #[(ZkEntry.salt s : ZkEntry T)] : Option (Array (ZkEntry T)))).map
          (Array.map (zkEntryK g saltK)) := by
    funext p
    cases saltOf top salts indices p.2 p.1 index <;> simp [zkEntryK]
  unfold saltRowsZ at h
  unfold saltRowsK
  simp only [List.mapM_toArray] at h ⊢
  have hf' : (fun (x : ℕ × ℕ) => match x with
      | (h, g) => (do
          let s ← saltOf top salts indices g h index
          pure #[saltK s] : Option (Array K))) =
      fun (x : ℕ × ℕ) => ((match x with
        | (h, g) => (do
          let s ← saltOf top salts indices g h index
          pure #[(ZkEntry.salt s : ZkEntry T)] : Option (Array (ZkEntry T)))).map
            (Array.map (zkEntryK g saltK))) := by
    funext x
    obtain ⟨a, b⟩ := x
    exact congrFun hf (a, b)
  rw [hf', list_mapM_option_map]
  cases hl : List.mapM (fun (x : ℕ × ℕ) => match x with
      | (h, g) => (do
          let s ← saltOf top salts indices g h index
          pure #[(ZkEntry.salt s : ZkEntry T)] : Option (Array (ZkEntry T)))) hs.zipIdx with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq, Functor.map] at h ⊢
    subst h
    apply Array.toList_inj.mp
    simp

omit [DecidableEq F] in
/-- The augmented rows of a query are its opened rows, then its salt rows. -/
theorem augmentQuery_eq {T : Type} (top : ℕ) (hs : List ℕ) (salts : Array (Array Salt16))
    (indices : Array ℕ) (index : ℕ) (rows : Array (Array T)) :
    augmentQuery top hs salts indices index rows =
      (saltRowsZ T top hs salts indices index).map
        fun sr => rows.map (·.map ZkEntry.val) ++ sr := by
  simp only [augmentQuery, saltRowsZ, bind_pure_comp]
  rfl

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The augmented rows of a query in the model field** are the opened rows in
the model field, then the salt rows in the model field. -/
theorem augmentQuery_map {T : Type} (g : T → K) (saltK : Salt16 → K) {top : ℕ} {hs : List ℕ}
    {salts : Array (Array Salt16)} {indices : Array ℕ} {index : ℕ} {rows : Array (Array T)}
    {aug : Array (Array (ZkEntry T))}
    (h : augmentQuery top hs salts indices index rows = some aug) :
    aug.map (·.map (zkEntryK g saltK)) =
      rows.map (·.map g) ++ saltRowsK saltK top hs salts indices index := by
  rw [augmentQuery_eq] at h
  obtain ⟨sr, hsr, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [saltRowsK_of_saltRowsZ g saltK hsr, Array.map_append, Array.map_map]
  congr 1
  refine Array.ext (by simp) fun i h₁ h₂ => ?_
  simp [Array.map_map, Function.comp_def, zkEntryK]

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **All augmented rows of a batch in the model field** are the opened rows in
the model field, each followed by its salt rows in the model field. -/
theorem augmentRows_map {T : Type} (g : T → K) (saltK : Salt16 → K) {top : ℕ} {hs : List ℕ}
    {salts : Array (Array Salt16)} {indices : Array ℕ} {openedRows : Array (Array (Array T))}
    {rows : Array (Array (Array (ZkEntry T)))}
    (h : augmentRows top hs salts indices openedRows = some rows) :
    rows.map (fun r => r.map (fun row => row.map (zkEntryK g saltK))) =
      Array.ofFn (n := indices.size) fun k =>
        (openedRows.getD k.val #[]).map (·.map g) ++
          saltRowsK saltK top hs salts indices indices[k] := by
  unfold augmentRows at h
  dsimp only at h
  split at h
  · next hall =>
    cases h
    refine Array.ext (by simp [augmentAll]) fun k h₁ h₂ => ?_
    have hk : k < indices.size := by simpa [augmentAll] using h₁
    have hsz : k < (augmentAll top hs salts indices openedRows).size := by
      simp [augmentAll, hk]
    have hsome := Array.all_eq_true.mp hall k hsz
    have hget : (augmentAll top hs salts indices openedRows)[k]'hsz =
        augmentQuery top hs salts indices indices[k] (openedRows.getD k #[]) := by
      simp [augmentAll]
    rw [hget] at hsome
    obtain ⟨aug, haug⟩ := Option.isSome_iff_exists.mp hsome
    simp only [Array.getElem_map, Array.getElem_ofFn, hget, haug, Option.getD_some]
    exact augmentQuery_map g saltK haug
  · cases h

end Salts

/-! ## Hiding proofs without their paths -/

section Unhide

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- A hiding opening proof with its authentication data dropped: the opened
values, the sibling values and the commitments of the folding rounds. -/
def _root_.CertiFri.FriProof.unhide (p : FriProof F EF D (HidingProof D) (HidingProof D)) :
    FriProof F EF D (Array (List D)) (Array (List D)) where
  commitPhaseCommits := p.commitPhaseCommits
  commitPowWitnesses := p.commitPowWitnesses
  inputOpenings := p.inputOpenings.map fun o => { openedValues := o.openedValues, openingProof := #[] }
  commitPhaseOpenings := p.commitPhaseOpenings.map fun o =>
    { logArity := o.logArity, siblingValues := o.siblingValues, openingProof := #[] }
  finalPoly := p.finalPoly
  queryPowWitness := p.queryPowWitness

omit [FieldOps EF] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
theorem unhide_shapeOkMultiArity (arities : List ℕ) (params : FriParams) (shape : ClaimShape)
    (commitments : Array D) (points values : Array EF)
    (p : FriProof F EF D (HidingProof D) (HidingProof D)) :
    Fri.shapeOkMultiArity (F := F) arities params shape commitments points values p.unhide =
      Fri.shapeOkMultiArity (F := F) arities params shape commitments points values p := by
  unfold Fri.shapeOkMultiArity
  dsimp only
  simp only [FriProof.unhide, Array.size_map]
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) ?_ rfl) rfl) ?_
  · refine congrArg₂ (· && ·) rfl (congrArg (List.all _) (funext fun i => ?_))
    rw [Array.getElem?_map]
    cases p.commitPhaseOpenings[i]? <;> rfl
  · refine congrArg (List.all _) (funext fun b => ?_)
    rw [Array.getElem?_map]
    cases p.inputOpenings[b]? <;> rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem unhide_queryRows (p : FriProof F EF D (HidingProof D) (HidingProof D)) (t : ℕ) :
    Fri.queryRows p.unhide t = Fri.queryRows p t := by
  unfold Fri.queryRows FriProof.unhide
  refine Array.ext (by simp) fun i h₁ h₂ => ?_
  simp [Array.getElem_map]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem unhide_siblingsMulti (p : FriProof F EF D (HidingProof D) (HidingProof D)) (i t : ℕ) :
    Fri.siblingsMulti p.unhide i t = Fri.siblingsMulti p i t := by
  unfold Fri.siblingsMulti FriProof.unhide
  simp only [Array.getElem?_map]
  cases p.commitPhaseOpenings[i]? <;> rfl

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem unhide_queryResultTensorMulti (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (points values : Array EF) (p : FriProof F EF D (HidingProof D) (HidingProof D))
    (ch : TensorChallenges EF) (t : ℕ) :
    queryResultTensorMulti (F := F) params shape arities points values p.unhide ch t =
      queryResultTensorMulti (F := F) params shape arities points values p ch t := by
  have hsib : (fun i => Fri.siblingsMulti p.unhide i t) = fun i => Fri.siblingsMulti p i t :=
    funext fun i => unhide_siblingsMulti p i t
  unfold queryResultTensorMulti Fri.checkQueryTensorMulti
  rw [unhide_queryRows, hsib]
  rfl

end Unhide

/-! ## The model proof of a `v6-zk` shard -/

section ModelZk

variable (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape) (saltK : Salt16 → K)

/-- The dimensions of input batch `b` of the opening protocol. -/
abbrev inDims (b : ℕ) : Array Dimensions := batchDims params.logBlowup (shape.getD b [])

/-- The query indices of input batch `b`, in its tree. -/
def inIdxs {q : ℕ} (idx : Fin q → ℕ) (b : ℕ) : Array ℕ :=
  Array.ofFn fun t => idx t >>>
    (logMaxHeight params.logBlowup shape - Merkle.maxLogHeight (inDims params shape b).toList)

/-- The query indices of folding round `i` (of cumulative log-arity `c`). -/
def comIdxs {q : ℕ} (idx : Fin q → ℕ) (c : ℕ) : Array ℕ :=
  Array.ofFn fun t => idx t >>> c

/-- The salts of input batch `b` of a hiding proof. -/
def inSalts (proof : FriProof F EF D (HidingProof D) (HidingProof D)) (b : ℕ) :
    Array (Array Salt16) :=
  match proof.inputOpenings[b]? with
  | some o => o.openingProof.salts
  | none => #[]

/-- The salts of folding round `i` of a hiding proof. -/
def comSalts (proof : FriProof F EF D (HidingProof D) (HidingProof D)) (i : ℕ) :
    Array (Array Salt16) :=
  match proof.commitPhaseOpenings[i]? with
  | some o => o.openingProof.salts
  | none => #[]

/-- **The model proof of a hiding opening proof**, with the paths `inPaths`
and `comPaths`: the input rows are the augmented rows (the opened rows in the
model field, then the salt rows). -/
def modelProofZk (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (idx : Fin params.numQueries → ℕ) (inPaths comPaths : Array (Array (List D))) :
    Compiled.MultiProof K D shape.length params.numQueries where
  inputRows := fun b t =>
    (modelProofMulti m params shape proof.unhide).inputRows b t ++
      saltRowsK saltK (Merkle.maxLogHeight (inDims params shape b.val).toList)
        (heights (inDims params shape b.val)) (inSalts proof b.val)
        (inIdxs params shape idx b.val) (idx t >>>
          (logMaxHeight params.logBlowup shape -
            Merkle.maxLogHeight (inDims params shape b.val).toList))
  inputPaths := fun b t => (inPaths.getD b.val #[]).getD t.val []
  siblings := (modelProofMulti m params shape proof.unhide).siblings
  commitPaths := fun i t => (comPaths.getD i #[]).getD t.val []

/-- The salt rows of folding round `i` at query `t`, in the model field. -/
def comSaltRows (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (P : Compiled.MultiParams K) (idx : Fin P.queries → ℕ) (i : ℕ) (t : Fin P.queries) :
    Array (Array K) :=
  saltRowsK saltK (Merkle.maxLogHeight (P.commitDims i).toList) (heights (P.commitDims i))
    (comSalts proof i) (comIdxs idx (P.cum (i + 1))) (idx t >>> P.cum (i + 1))

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- On every real matrix slot, `modelProofZk` opens the same entry as
`modelProofMulti ... proof.unhide`, provided each batch opens `dims.size` rows. -/
theorem opened_modelProofZk {arities : List ℕ} (wf : WellFormed m params shape)
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (idx : Fin params.numQueries → ℕ) (inPaths comPaths : Array (Array (List D)))
    (hsz : ∀ (b : Fin shape.length) (t : Fin params.numQueries),
      ((modelProofMulti m params shape proof.unhide).inputRows b t).size =
        (inDims params shape b.val).size)
    (t : Fin params.numQueries) {j : ℕ} (hj : j ≤ arities.length) :
    (modelParamsMulti m params shape arities wf hpos hsum).opened
        (modelProofZk m params shape saltK proof idx inPaths comPaths) t j =
      (modelParamsMulti m params shape arities wf hpos hsum).opened
        (modelProofMulti m params shape proof.unhide) t j := by
  let P := modelParamsMulti m params shape arities wf hpos hsum
  funext k
  obtain ⟨d, hd, -, -⟩ := P.slot_dims j hj k
  have hdim : (P.slot j k).matrix < (inDims params shape (P.slot j k).batch.val).size :=
    (Array.getElem?_eq_some_iff.mp hd).1
  have hlt : (P.slot j k).matrix <
      ((modelProofMulti m params shape proof.unhide).inputRows (P.slot j k).batch t).size := by
    have heq := hsz (P.slot j k).batch t
    omega
  unfold Compiled.MultiParams.opened Compiled.entry
  dsimp only [modelProofZk]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hlt]

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem reducedTensor_modelProofZk {arities : List ℕ} (wf : WellFormed m params shape)
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (idx : Fin params.numQueries → ℕ) (inPaths comPaths : Array (Array (List D)))
    (hsz : ∀ (b : Fin shape.length) (t : Fin params.numQueries),
      ((modelProofMulti m params shape proof.unhide).inputRows b t).size =
        (inDims params shape b.val).size)
    (W M : ℕ) (coord : ∀ j, Fin ((modelParamsMulti m params shape arities wf hpos hsum).numClaims j) →
      Fin M × Fin W)
    (msg0 : Compiled.Msg K D shape.length) (r : TensorChal K W M) (x : ℕ)
    (t : Fin params.numQueries) {j : ℕ} (hj : j ≤ arities.length) :
    (modelParamsMulti m params shape arities wf hpos hsum).reducedTensor W M coord msg0
        ((modelParamsMulti m params shape arities wf hpos hsum).opened
          (modelProofZk m params shape saltK proof idx inPaths comPaths) t) r x j =
      (modelParamsMulti m params shape arities wf hpos hsum).reducedTensor W M coord msg0
        ((modelParamsMulti m params shape arities wf hpos hsum).opened
          (modelProofMulti m params shape proof.unhide) t) r x j := by
  unfold Compiled.MultiParams.reducedTensor
  rw [opened_modelProofZk m params shape saltK wf hpos hsum proof idx inPaths comPaths hsz t hj]

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem foldedTensor_modelProofZk {arities : List ℕ} (wf : WellFormed m params shape)
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (idx : Fin params.numQueries → ℕ) (inPaths comPaths : Array (Array (List D)))
    (hsz : ∀ (b : Fin shape.length) (t : Fin params.numQueries),
      ((modelProofMulti m params shape proof.unhide).inputRows b t).size =
        (inDims params shape b.val).size)
    (W M : ℕ) (coord : ∀ j, Fin ((modelParamsMulti m params shape arities wf hpos hsum).numClaims j) →
      Fin M × Fin W)
    (msg0 : Compiled.Msg K D shape.length) (r : TensorChal K W M) (β : ℕ → K) (x : ℕ)
    (t : Fin params.numQueries) :
    ∀ i ≤ arities.length,
      (modelParamsMulti m params shape arities wf hpos hsum).foldedTensor W M coord
          (modelProofZk m params shape saltK proof idx inPaths comPaths) msg0 r β x t i =
        (modelParamsMulti m params shape arities wf hpos hsum).foldedTensor W M coord
          (modelProofMulti m params shape proof.unhide) msg0 r β x t i
  | 0, _ =>
    let P := modelParamsMulti m params shape arities wf hpos hsum
    (P.foldedTensor_zero W M coord _ msg0 r β x t).trans
      ((reducedTensor_modelProofZk m params shape saltK wf hpos hsum proof idx inPaths comPaths
        hsz W M coord msg0 r x t (Nat.zero_le _)).trans
        (P.foldedTensor_zero W M coord _ msg0 r β x t).symm)
  | i + 1, hi =>
    let P := modelParamsMulti m params shape arities wf hpos hsum
    have ih := foldedTensor_modelProofZk wf hpos hsum proof idx inPaths comPaths hsz W M coord
      msg0 r β x t i (Nat.le_of_succ_le hi)
    have hred := reducedTensor_modelProofZk m params shape saltK wf hpos hsum proof idx inPaths
      comPaths hsz W M coord msg0 r x t hi
    (P.foldedTensor_succ W M coord _ msg0 r β x t i).trans
      ((congrArg₂ (· + ·)
        (congrArg (foldRowMultiM P.ω P.n (P.logArity i) (P.cum i)
            (x >>> (P.cum i + P.logArity i)) (β i))
          (congrArg (fun v => Compiled.placeRowMultiM (2 ^ P.logArity i) v
              ((modelProofMulti m params shape proof.unhide).siblings i t)
              ((x >>> P.cum i) % 2 ^ P.logArity i)) ih))
        (congrArg (β i ^ 2 ^ P.logArity i * ·) hred)).trans
        (P.foldedTensor_succ W M coord _ msg0 r β x t i).symm)

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem commitRowTensor_modelProofZk {arities : List ℕ} (wf : WellFormed m params shape)
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (idx : Fin params.numQueries → ℕ) (inPaths comPaths : Array (Array (List D)))
    (hsz : ∀ (b : Fin shape.length) (t : Fin params.numQueries),
      ((modelProofMulti m params shape proof.unhide).inputRows b t).size =
        (inDims params shape b.val).size)
    (W M : ℕ) (coord : ∀ j, Fin ((modelParamsMulti m params shape arities wf hpos hsum).numClaims j) →
      Fin M × Fin W)
    (msg0 : Compiled.Msg K D shape.length) (r : TensorChal K W M) (β : ℕ → K) (x : ℕ)
    (t : Fin params.numQueries) {i : ℕ} (hi : i < arities.length) :
    (modelParamsMulti m params shape arities wf hpos hsum).commitRowTensor W M coord
        (modelProofZk m params shape saltK proof idx inPaths comPaths) msg0 r β x t i =
      (modelParamsMulti m params shape arities wf hpos hsum).commitRowTensor W M coord
        (modelProofMulti m params shape proof.unhide) msg0 r β x t i := by
  unfold Compiled.MultiParams.commitRowTensor
  rw [foldedTensor_modelProofZk m params shape saltK wf hpos hsum proof idx inPaths comPaths hsz
    W M coord msg0 r β x t i hi.le]
  rfl

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem finalCheckTensor_modelProofZk {arities : List ℕ} (wf : WellFormed m params shape)
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (proof : FriProof F EF D (HidingProof D) (HidingProof D))
    (idx : Fin params.numQueries → ℕ) (inPaths comPaths : Array (Array (List D)))
    (hsz : ∀ (b : Fin shape.length) (t : Fin params.numQueries),
      ((modelProofMulti m params shape proof.unhide).inputRows b t).size =
        (inDims params shape b.val).size)
    (W M : ℕ) (coord : ∀ j, Fin ((modelParamsMulti m params shape arities wf hpos hsum).numClaims j) →
      Fin M × Fin W)
    (msg : ℕ → Compiled.Msg K D shape.length) (r : TensorChal K W M) (β : ℕ → K) :
    (modelParamsMulti m params shape arities wf hpos hsum).FinalCheckTensor W M coord
        (modelProofZk m params shape saltK proof idx inPaths comPaths) msg r β idx ↔
      (modelParamsMulti m params shape arities wf hpos hsum).FinalCheckTensor W M coord
        (modelProofMulti m params shape proof.unhide) msg r β idx := by
  unfold Compiled.MultiParams.FinalCheckTensor
  refine forall_congr' fun t => ?_
  have hf := foldedTensor_modelProofZk m params shape saltK wf hpos hsum proof idx inPaths comPaths
    hsz W M coord (msg 0) r β (idx t) t arities.length le_rfl
  exact ⟨fun h => hf.symm.trans h, fun h => hf.trans h⟩

end ModelZk

/-! ## Monadic path restoration and the `v6-zk` shard computation -/

section ShardCompZk

variable (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (zp : ZkParams) (saltK : Salt16 → K)

/-- The compiled multi-arity parameters of one `v6-zk` shard. -/
noncomputable def shardParamsZk
    (pproof : Proof F EF D (HidingProof D) (HidingProof D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)) : Compiled.MultiParams K :=
  modelParamsMulti M.toFieldModel sys.fri
    (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)
    (scheduleOfShape sys.fri
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
    (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)

/-- Monadic path restoration for one `v6-zk` shard: restores the per-query
authentication paths of the salted (augmented) trees of every input batch and
every variable-arity folding round. -/
noncomputable def restoreShardPathsZkM
    (pproof : Proof F EF D (HidingProof D) (HidingProof D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((shardParamsZk M sys hcap zp pproof htwo).rounds + 2))) :
    OracleComp (STAns F EF D K fslots slots width)
      (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  let shape := starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := shardParamsZk M sys hcap zp pproof htwo
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let pf0 := modelProofMulti M.toFieldModel sys.fri shape pproof.openingProof.unhide
  let ζ := rep M (tFieldAt (chalsOf t) 3)
  let msg0 := viewMulti M.toFieldModel sys.fri shape arities
    (messagesMulti sys.fri arities
      ((openingClaimsZk sys pproof ζ).map (·.commitment))
      (claimPoints (openingClaimsZk sys pproof ζ))
      (claimValues (openingClaimsZk sys pproof ζ))
      pproof.openingProof 0)
  let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4)
  let βM := fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0
  let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  (mapM_oc (fun b : Fin P.batches =>
      let pruned := match pproof.openingProof.inputOpenings[b.val]? with
        | some o => o.openingProof.pruned
        | none => ⟨#[]⟩
      restorePathsM (Msg := RawMsg F EF D) (Chal := UTensorChal K fslots slots width)
        (augmentDims (P.dims b))
        (inIdxs sys.fri shape idxM b.val)
        (Array.ofFn ((modelProofZk M.toFieldModel sys.fri shape saltK pproof.openingProof idxM
          #[] #[]).inputRows b))
        pruned)
    (List.finRange P.batches)).bind fun inOpts =>
    (mapM_oc (fun i : ℕ =>
        let pruned := match pproof.openingProof.commitPhaseOpenings[i]? with
          | some o => o.openingProof.pruned
          | none => ⟨#[]⟩
        restorePathsM (Msg := RawMsg F EF D) (Chal := UTensorChal K fslots slots width)
          (augmentDims (P.commitDims i))
          (comIdxs idxM (P.cum (i + 1)))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
                pf0 msg0 rT βM (idxM k) k i] ++
              comSaltRows saltK pproof.openingProof P idxM i k)
          pruned)
      (List.range P.rounds)).bind fun comOpts =>
      match inOpts.mapM id, comOpts.mapM id with
      | some inL, some comL => .pure (some (inL.toArray, comL.toArray))
      | _, _ => .pure none

/-- The compiled hiding verifier step of `shardCompZk` once the salted paths are
restored. -/
noncomputable def shardVerifyZkM
    (pproof : Proof F EF D (HidingProof D) (HidingProof D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((shardParamsZk M sys hcap zp pproof htwo).rounds + 2)))
    (inPaths comPaths : Array (Array (List D))) :
    OracleComp (STAns F EF D K fslots slots width) Bool :=
  (shardParamsZk M sys hcap zp pproof htwo).verifyWithTensorHiding
    (maxWidth (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
    (maxOpeningsPerHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
    (tensorCoordMulti sys.fri
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri
        (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)))
    (modelProofZk M.toFieldModel sys.fri
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)
      saltK pproof.openingProof
      (fun k => (tAnsAt (chalsOf t) (5 + (shardParamsZk M sys hcap zp pproof htwo).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (shardParamsZk M sys hcap zp pproof htwo).n)
      inPaths comPaths)
    (comSaltRows saltK pproof.openingProof (shardParamsZk M sys hcap zp pproof htwo)
      (fun k => (tAnsAt (chalsOf t) (5 + (shardParamsZk M sys hcap zp pproof htwo).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (shardParamsZk M sys hcap zp pproof htwo).n))
    (fun j => viewMulti M.toFieldModel sys.fri
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri
        (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
      (messagesMulti sys.fri
        (scheduleOfShape sys.fri
          (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
        ((openingClaimsZk sys pproof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
        (claimPoints (openingClaimsZk sys pproof (rep M (tFieldAt (chalsOf t) 3))))
        (claimValues (openingClaimsZk sys pproof (rep M (tFieldAt (chalsOf t) 3))))
        pproof.openingProof j))
    (tensorChalOfAns
      (maxWidth (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees))
      (tAnsAt (chalsOf t) 4))
    (fun i => if i < (shardParamsZk M sys hcap zp pproof htwo).rounds then
      tFieldAt (chalsOf t) (5 + i) else 0)
    (fun k => (tAnsAt (chalsOf t) (5 + (shardParamsZk M sys hcap zp pproof htwo).rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
      (shardParamsZk M sys hcap zp pproof htwo).n)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardVerifyZkM
    (pproof : Proof F EF D (HidingProof D) (HidingProof D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((shardParamsZk M sys hcap zp pproof htwo).rounds + 2)))
    (inPaths comPaths : Array (Array (List D))) :
    (shardVerifyZkM M sys hcap zp saltK pproof htwo t inPaths comPaths).QueryBound
      (shardParamsZk M sys hcap zp pproof htwo).verifierQueries :=
  (shardParamsZk M sys hcap zp pproof htwo).queryBound_verifyWithTensorHiding _ _ _ _ _ _ _ _ _

/-- **Oracle queries of verifying one `v6-zk` shard:** `deriveA` on `nextMsgZk`,
then `restoreShardPathsZkM`, then `shardVerifyZkM`
(`Compiled.MultiParams.verifyWithTensorHiding`). -/
noncomputable def shardCompZk
    (pproof : Proof F EF D (HidingProof D) (HidingProof D)) (m0 mid : RawMsg F EF D) :
    OracleComp (STAns F EF D K fslots slots width) Bool :=
  if h : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) then
    (deriveA (fun _ : HashQuery K D => D)
      (nextMsgZk M sys zp pproof m0 mid)
      (4 + ((shardParamsZk M sys hcap zp pproof h).rounds + 2))).bind fun t =>
      (restoreShardPathsZkM M sys hcap zp saltK pproof h t).bind fun opt =>
        match opt with
        | some (inPaths, comPaths) => shardVerifyZkM M sys hcap zp saltK pproof h t inPaths comPaths
        | none => .pure false
  else .pure false

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem length_starkShapeZk_le (sys : System F D) (d rw : ℕ) (active : Array Bool)
    (logDegrees : Array ℕ) :
    (starkShapeZk sys d rw active logDegrees).length ≤ 4 := by
  unfold starkShapeZk
  cases sys.preprocessedCommit <;> exact Nat.le_of_ble_eq_true rfl

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_restoreShardPathsZkM
    (pproof : Proof F EF D (HidingProof D) (HidingProof D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((shardParamsZk M sys hcap zp pproof htwo).rounds + 2))) :
    (restoreShardPathsZkM M sys hcap zp saltK pproof htwo t).QueryBound
      (shardParamsZk M sys hcap zp pproof htwo).verifierQueries := by
  unfold restoreShardPathsZkM
  dsimp only
  set P := shardParamsZk M sys hcap zp pproof htwo
  refine (QueryBound.bind
    (n := P.batches * (P.queries * (3 * P.n + 1)))
    (m := P.rounds * (P.queries * (3 * P.n + 1)) + 0)
    ?_ fun inOpts =>
      QueryBound.bind (n := P.rounds * (P.queries * (3 * P.n + 1))) (m := 0)
        ?_ fun comOpts => ?_).mono ?_
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1))
      (fun b => by
        refine (queryBound_restorePathsM _ _ _ _).mono ?_
        rw [inIdxs, Array.size_ofFn, Hiding.maxLogHeight_augmentDims]
        have hle := P.height_le b
        dsimp only [P, shardParamsZk] at hle ⊢
        exact Nat.mul_le_mul_left _ (by omega))
      (List.finRange _)).mono ?_
    rw [List.length_finRange]
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1))
      (fun i => by
        refine (queryBound_restorePathsM _ _ _ _).mono ?_
        rw [comIdxs, Array.size_ofFn, Hiding.maxLogHeight_augmentDims]
        have hdim : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
          simp only [Compiled.MultiParams.commitDims, List.toList_toArray, Merkle.maxLogHeight]
          omega
        dsimp only [P] at hdim ⊢
        exact Nat.mul_le_mul_left _ (by omega))
      (List.range _)).mono ?_
    rw [List.length_range]
  · split <;> exact queryBound_pure _ 0
  · dsimp only [P]; simp only [Compiled.MultiParams.verifierQueries]; ring_nf; omega

omit [DecidableEq F] [DecidableEq EF] in
/-- **`v6-zk` shard verification satisfies `shardQueriesPruned`** (the salt
matrices do not make the trees taller). -/
theorem queryBound_shardCompZk
    (pproof : Proof F EF D (HidingProof D) (HidingProof D)) (m0 mid : RawMsg F EF D) :
    (shardCompZk (fslots := fslots) (slots := slots) (width := width)
      M sys hcap zp saltK pproof m0 mid).QueryBound
      (shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F))) := by
  unfold shardCompZk
  split
  · next h =>
    let P := shardParamsZk M sys hcap zp pproof h
    have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
    have hbatches : P.batches ≤ 4 :=
      length_starkShapeZk_le sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees
    have hvq : P.verifierQueries ≤
        (4 + TwoAdicOps.twoAdicity (F := F)) *
          (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
      unfold Compiled.MultiParams.verifierQueries
      exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
    have hle : (4 + (P.rounds + 2)) + (P.verifierQueries + P.verifierQueries) ≤
        shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) := by
      unfold shardQueriesPruned
      omega
    refine QueryBound.mono ?_ hle
    refine QueryBound.bind (m := P.verifierQueries + P.verifierQueries)
      (queryBound_deriveA _ _) fun t => ?_
    refine QueryBound.bind (m := P.verifierQueries)
      (queryBound_restoreShardPathsZkM M sys hcap zp saltK pproof h t) fun opt => ?_
    rcases opt with _ | ⟨inPaths, comPaths⟩
    · exact queryBound_pure _ P.verifierQueries
    · exact queryBound_shardVerifyZkM M sys hcap zp saltK pproof h t inPaths comPaths
  · exact queryBound_pure _ _

end ShardCompZk

/-! ## Executable `hidingMmcs` to model hiding checks -/

section ExecToHiding

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private lemma mapM_id_eq_some_of_forallZk {α : Type*} (l : List (Option α)) (r : List α)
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

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem extsIn_finalMessageMultiZk (m : FieldModel F EF K) (arities : List ℕ)
    (finalPoly : Array EF) :
    extsIn m (finalMessageMulti (F := F) (D := D) arities finalPoly) =
      finalPoly.toList.map m.ext.toModel := by
  have hbase : extsIn m (arities.map fun a => (Observation.base (fieldOfNat (F := F) a) :
      Observation F EF D)) = [] := by
    induction arities with
    | nil => rfl
    | cons a as ih => simp [extsIn]
  rw [finalMessageMulti, Arith.extsIn_append, Arith.extsIn_map_ext, hbase, List.append_nil]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem extsIn_messagesMulti_lastZk (m : FieldModel F EF K) (params : FriParams)
    (arities : List ℕ) {commitments : Array D} {points values : Array EF}
    {InputProof CommitProof : Type} (proof : FriProof F EF D InputProof CommitProof) :
    extsIn m (messagesMulti params arities commitments points values proof (arities.length + 1)) =
      proof.finalPoly.toList.map m.ext.toModel := by
  have hnot : ¬ (arities.length + 1 ≤ arities.length) := by omega
  simp only [messagesMulti, Nat.succ_ne_zero, ↓reduceIte, hnot, Arith.extsIn_append,
    extsIn_finalMessageMultiZk]
  split <;> simp [extsIn]

omit [DecidableEq F] [DecidableEq EF] in
/-- **Executable `verifyWithTensorMulti` over `hidingMmcs` restores the salted
paths and makes `Compiled.MultiParams.verifyWithTensorHiding` run to `true`.** -/
theorem verifyWithTensorHiding_of_hidingMmcs
    (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (wf : WellFormed m params shape)
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (saltK : Salt16 → K) {Mq : Type} {Cq : ℕ → Type}
    (f : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x)
    {coms : Array D} {pts vals : Array EF}
    {proof : FriProof F EF D (HidingProof D) (HidingProof D)}
    {ch : TensorChallenges EF}
    {msgM : ℕ → Compiled.Msg K D shape.length}
    {rT : PcsRbr.TensorChal K (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)}
    {βM : ℕ → K} {idxM : Fin params.numQueries → ℕ}
    (hfs : Fri.shapeOkMultiArity (F := F) arities params shape coms pts vals proof = true)
    (hag : AgreesTensorMulti m params shape arities coms pts vals proof.unhide ch msgM rT βM idxM)
    (hw : verifyWithTensorMulti (hidingMmcs (zkInputHasher m saltK (hasherOf f)))
      (hidingMmcs (zkFriHasher m saltK (hasherOf f))) params shape arities coms pts vals proof ch =
      true) :
    let P := modelParamsMulti m params shape arities wf hpos hsum
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight params.logBlowup shape
    let pf0 := modelProofMulti m params shape proof.unhide
    ch.powOk = true ∧
      (∀ (b : Fin P.batches) (t : Fin P.queries), (pf0.inputRows b t).size = (P.dims b).size) ∧
      ∃ (inPaths comPaths : Array (Array (List D))),
        ((List.finRange P.batches).map fun b =>
          restorePaths (hasherOf f) (augmentDims (P.dims b)) (inIdxs params shape idxM b.val)
            (Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b))
            (match proof.inputOpenings[b.val]? with
              | some o => o.openingProof.pruned | none => ⟨#[]⟩)).mapM id = some inPaths.toList ∧
        ((List.range P.rounds).map fun i =>
          restorePaths (hasherOf f) (augmentDims (P.commitDims i)) (comIdxs idxM (P.cum (i + 1)))
            (Array.ofFn fun k : Fin P.queries =>
              #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                  pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k)
            (match proof.commitPhaseOpenings[i]? with
              | some o => o.openingProof.pruned | none => ⟨#[]⟩)).mapM id = some comPaths.toList ∧
        (P.verifyWithTensorHiding (M' := Mq) (C := Cq) W Mopen
          (tensorCoordMulti params shape arities)
          (modelProofZk m params shape saltK proof idxM inPaths comPaths)
          (comSaltRows saltK proof P idxM) msgM rT βM idxM).run f = true := by
  intro P W Mopen pf0
  let H := hasherOf f
  have hfs0 : Fri.shapeOkMultiArity (F := F) arities params shape coms pts vals proof.unhide = true := by
    rw [unhide_shapeOkMultiArity]; exact hfs
  have hqpos : params.numQueries ≠ 0 := by
    have h := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hw' : (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (hidingMmcs (zkInputHasher m saltK H)) params shape
        coms proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities pts vals proof ch k.val).all (·.ok)
      && commitChecksMulti (hidingMmcs (zkFriHasher m saltK H)) params.numQueries
        (logMaxHeight params.logBlowup shape) arities
        proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities pts vals proof ch k.val).map
          (·.rows))) = true := hw
  simp only [Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨⟨⟨hpowB, -⟩, -⟩, hinH⟩, hqOk⟩, hcomH⟩ := hw'
  have hok_all : ∀ k : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities pts vals proof.unhide ch k.val).ok =
        true := fun k => by
    rw [unhide_queryResultTensorMulti]
    have := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    simpa using this
  have hwidths_all : ∀ t : Fin params.numQueries, ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof.unhide t.val) o.batch o.matrix).size = o.width := fun t o ho => by
    have hq := hok_all t
    simp only [queryResultTensorMulti, checkQueryTensorMulti, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq] at hq
    exact hq.1.1.1 o ho
  -- 1. Input batches
  have hinEach : ∀ b : Fin P.batches,
      ∃ (root : D) (o : BatchOpening F (HidingProof D)) (paths : Array (List D)),
        coms[b.val]? = some root ∧
        proof.inputOpenings[b.val]? = some o ∧
        (∀ t : Fin P.queries, (pf0.inputRows b t).size = (P.dims b).size) ∧
        paths.size = P.queries ∧
        restorePaths H (augmentDims (P.dims b)) (inIdxs params shape idxM b.val)
          (Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b))
          o.openingProof.pruned = some paths ∧
        Merkle.verifyOpenings H ((msgM 0).inputRoots b) (augmentDims (P.dims b))
          (Array.ofFn fun t =>
            idxM t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList))
          (Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b))
          paths = true := by
    intro b
    simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hinH
    have hb := hinH b.val b.isLt
    split at hb
    · next root o hroot ho =>
      have hidx_ne : (Array.ofFn (n := params.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight params.logBlowup shape -
              Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b.val [])).toList)).isEmpty =
          false := by
        cases hc : Array.isEmpty _
        · rfl
        · exact absurd (by simpa using Array.isEmpty_iff_size_eq_zero.mp hc) hqpos
      obtain ⟨hrowsSz, hrowsAll, augRows, paths, haug, hrest, hver⟩ := hidingMmcs_accepts hb hidx_ne
      rw [Array.size_ofFn] at hrowsSz
      obtain ⟨-, hpathsSz⟩ := Exec.Checks.size_of_verifyOpenings hver
      rw [Array.size_ofFn] at hpathsSz
      have ho' : proof.inputOpenings[b.val]? = some (o : BatchOpening F (HidingProof D)) := ho
      have ho0 : proof.unhide.inputOpenings[b.val]? =
          some { openedValues := o.openedValues, openingProof := #[] } := by
        simp only [FriProof.unhide, Array.getElem?_map, ho']
        rfl
      have hidx_eq : inIdxs params shape idxM b.val =
          (Array.ofFn (n := params.numQueries) fun k =>
            ch.indices.getD k.val 0 >>>
              (logMaxHeight params.logBlowup shape -
                Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b.val [])).toList)) := by
        unfold inIdxs inDims
        congr 1; funext k; rw [hag.index k]
      have hsz_b : ∀ t : Fin P.queries, (pf0.inputRows b t).size = (P.dims b).size := by
        intro t
        have ht : t.val < o.openedValues.size := by rw [hrowsSz]; exact t.isLt
        have hall := beq_iff_eq.mp (Array.all_eq_true.mp hrowsAll t.val ht)
        simp only [pf0, modelProofMulti, queryRows, Array.size_map]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho0, Option.map_some, Option.getD_some,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
        exact hall
      have haugMap : augRows.map (fun r => r.map (fun row => row.map (zkEntryK m.base.toModel saltK))) =
          Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b) := by
        rw [augmentRows_map m.base.toModel saltK haug]
        refine Array.ext (by simp) fun t h₁ h₂ => ?_
        have ht : t < params.numQueries := by simpa using h₂
        simp only [Array.getElem_ofFn, modelProofZk, modelProofMulti, queryRows, inSalts, ho']
        have hopen : (Array.map (fun o => o.openedValues.getD t #[])
            proof.unhide.inputOpenings).getD b.val #[] = o.openedValues.getD t #[] := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho0, Option.map_some,
            Option.getD_some]
        rw [hopen]
        refine congrArg ((o.openedValues.getD t #[]).map (·.map m.base.toModel) ++ ·) ?_
        have hidx_elem :
            (Array.ofFn (n := params.numQueries) fun k =>
              ch.indices.getD k.val 0 >>>
                (logMaxHeight params.logBlowup shape -
                  Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b.val [])).toList))[t]'(by simp [ht]) =
              idxM ⟨t, ht⟩ >>>
                (logMaxHeight params.logBlowup shape - Merkle.maxLogHeight (inDims params shape b.val).toList) := by
          simp only [Array.getElem_ofFn, inDims, hag.index ⟨t, ht⟩]
        exact congrArg₂
          (saltRowsK saltK (Merkle.maxLogHeight (inDims params shape b.val).toList)
            (heights (inDims params shape b.val)) (o.openingProof : HidingProof D).salts)
          hidx_eq.symm hidx_elem
      have hrestM : restorePaths H (augmentDims (P.dims b)) (inIdxs params shape idxM b.val)
          (Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b))
          o.openingProof.pruned = some paths := by
        rw [← haugMap, hidx_eq]
        exact (restorePaths_map (zkEntryK m.base.toModel saltK) H (augmentDims (P.dims b)) _
          augRows o.openingProof.pruned).symm.trans hrest
      have hroot_eq : (msgM 0).inputRoots b = root := by
        rw [hag.msg 0 (Nat.zero_le _)]
        simp only [viewMulti, messagesMulti, ↓reduceIte, Checks.digestsIn_firstMessage,
          List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
      have hidx_aug : (Array.ofFn fun t =>
            idxM t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList)) =
          inIdxs params shape idxM b.val := by
        unfold inIdxs inDims
        congr 1; funext t
        rw [Hiding.maxLogHeight_augmentDims]
        rfl
      have hverM : Merkle.verifyOpenings H ((msgM 0).inputRoots b) (augmentDims (P.dims b))
          (Array.ofFn fun t =>
            idxM t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList))
          (Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b))
          paths = true := by
        rw [hroot_eq, hidx_aug, hidx_eq, ← haugMap]
        exact (verifyOpenings_map (zkEntryK m.base.toModel saltK) H root (augmentDims (P.dims b))
          _ augRows paths).symm.trans hver
      exact ⟨root, o, paths, hroot, ho', hsz_b, hpathsSz, hrestM, hverM⟩
    · exact absurd hb (by simp)
  have hsz_all : ∀ (b : Fin P.batches) (t : Fin P.queries), (pf0.inputRows b t).size = (P.dims b).size :=
    fun b t => (hinEach b).choose_spec.choose_spec.choose_spec.2.2.1 t
  -- 2. Final polynomial check (for `pf0`)
  have hfin0 : P.FinalCheckTensor W Mopen (tensorCoordMulti params shape arities)
      pf0 msgM rT βM idxM := by
    intro t
    have hq := hok_all t
    simp only [queryResultTensorMulti, checkQueryTensorMulti, Bool.and_eq_true] at hq
    have hfeq := (m.ext.beq_iff _ _).mp hq.2
    have hchain := (toModel_foldChainMulti m params shape arities wf hpos hsum hfs0 hag
      t (idxM t) (hwidths_all t) arities.length le_rfl).1
    have hdp : m.base.toModel (domainPoint (F := F) (logMaxHeight params.logBlowup shape)
        arities.sum (ch.indices.getD t.val 0 >>> arities.sum)) =
        pointOfIndex P.ω P.n (P.n - arities.sum) (idxM t >>> arities.sum) := by
      rw [← hag.index t]
      exact toModel_domainPoint m params shape wf hsum (idxM t >>> arities.sum)
    have hfp_sz : proof.unhide.finalPoly.size = params.finalPolyLen := by
      simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hfs0
      exact hfs0.1.1.2
    have hcoeffs : ((msgM (arities.length + 1)).finalCoeffs.take P.finalDegree) =
        proof.unhide.finalPoly.toList.map m.ext.toModel := by
      rw [hag.msg (arities.length + 1) le_rfl]
      simp only [viewMulti, extsIn_messagesMulti_lastZk]
      exact List.take_of_length_le (by simp [P, modelParamsMulti, hfp_sz])
    have hlhs : P.foldedTensor W Mopen (tensorCoordMulti params shape arities) pf0
        (msgM 0) rT βM (idxM t) t P.rounds =
        m.ext.toModel (foldChainMulti (F := F) (logMaxHeight params.logBlowup shape) arities
          (reducedOpeningsTensorMulti (F := F) (logMaxHeight params.logBlowup shape) arities
            (levelOpeningsMultiOf params shape arities) ch.schedule pts vals
            (queryRows proof.unhide t.val) (ch.indices.getD t.val 0))
          (fun k => siblingsMulti proof.unhide k t.val) ch.betas (ch.indices.getD t.val 0)
          arities.length).1 := by
      rw [← hag.index t]
      exact hchain.symm
    have hsum_ar : P.arities.sum = arities.sum := rfl
    show P.foldedTensor W Mopen (tensorCoordMulti params shape arities) pf0
        (msgM 0) rT βM (idxM t) t P.rounds =
      Compiled.hornerEval ((msgM (P.rounds + 1)).finalCoeffs.take P.finalDegree)
        (pointOfIndex P.ω P.n (P.n - P.arities.sum) (idxM t >>> P.arities.sum))
    rw [hlhs, hfeq, m.ext.horner_eq_eval, m.embed, hsum_ar, hdp, ← Compiled.hornerEval_eq_eval,
      ← hcoeffs]
    rfl
  -- 3. Commit-phase rounds
  have hcomEach : ∀ i : ℕ, i < P.rounds →
      ∃ (root : D) (o : CommitPhaseStep EF (HidingProof D)) (paths : Array (List D)),
        proof.commitPhaseCommits[i]? = some root ∧
        proof.commitPhaseOpenings[i]? = some o ∧
        paths.size = P.queries ∧
        restorePaths H (augmentDims (P.commitDims i)) (comIdxs idxM (P.cum (i + 1)))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k)
          o.openingProof.pruned = some paths ∧
        Merkle.verifyOpenings H (msgM (i + 1)).commitRoot (augmentDims (P.commitDims i))
          (Array.ofFn fun t => idxM t >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k)
          paths = true := by
    intro i hi
    simp only [Fri.commitChecksMulti, List.all_eq_true, List.mem_range] at hcomH
    have hci := hcomH i hi
    split at hci
    · next root o hroot ho =>
      have ho' : proof.commitPhaseOpenings[i]? = some (o : CommitPhaseStep EF (HidingProof D)) := ho
      have hidx_ne : (Array.ofFn (n := params.numQueries) fun t =>
          ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1)).isEmpty = false := by
        cases hc : Array.isEmpty _
        · rfl
        · exact absurd (by simpa using Array.isEmpty_iff_size_eq_zero.mp hc) hqpos
      obtain ⟨-, -, augRows, paths, haug, hrest, hver⟩ := hidingMmcs_accepts hci hidx_ne
      obtain ⟨-, hpathsSz⟩ := Exec.Checks.size_of_verifyOpenings hver
      rw [Array.size_ofFn] at hpathsSz
      have hi_ar : i < arities.length := hi
      have ha_eq : arities.getD i 1 = P.logArity i := by
        simp only [P, modelParamsMulti, Compiled.MultiParams.logArity,
          List.getD_eq_getElem _ _ hi_ar]
      have hdims_eq : #[Dimensions.mk (2 ^ arities.getD i 1)
          (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1))] = P.commitDims i := by
        rw [ha_eq]; rfl
      have hidx_eq : comIdxs idxM (P.cum (i + 1)) =
          (Array.ofFn (n := params.numQueries) fun t =>
            ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1)) := by
        unfold comIdxs
        congr 1; funext t; rw [hag.index t]; rfl
      have haugMap : augRows.map (fun r => r.map (fun row => row.map (zkEntryK m.ext.toModel saltK))) =
          Array.ofFn fun k : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k := by
        rw [augmentRows_map m.ext.toModel saltK haug]
        refine Array.ext (by simp [P, modelParamsMulti]) fun k h₁ h₂ => ?_
        have hk : k < P.queries := by simpa using h₂
        have hk' : k < params.numQueries := hk
        simp only [Array.getElem_ofFn, comSaltRows, comSalts]
        congr 1
        · have hget : (((Array.ofFn fun k : Fin params.numQueries =>
              queryResultTensorMulti (F := F) params shape arities pts vals proof ch k.val).map
              (·.rows)).getD k []).getD i #[] =
              (queryResultTensorMulti (F := F) params shape arities pts vals proof.unhide ch k).rows.getD
                i #[] := by
            have h1 := Exec.Checks.getD_map_ofFn (f := QueryResultMulti.rows)
              (r := fun k : Fin params.numQueries =>
                queryResultTensorMulti (F := F) params shape arities pts vals proof ch k.val)
              (d := []) ⟨k, hk'⟩
            rw [h1, unhide_queryResultTensorMulti]
          have hqr := rows_queryResultTensorMulti m params shape arities wf hpos hsum hfs0 hag
            ⟨k, hk'⟩ (hok_all ⟨k, hk'⟩) hi_ar
          have hrow_k :
              (Array.ofFn fun t : Fin params.numQueries =>
                #[((Array.map (fun x => x.rows)
                    (Array.ofFn fun k : Fin params.numQueries =>
                      queryResultTensorMulti (F := F) params shape arities pts vals proof ch k.val)).getD
                    t.val []).getD i #[]]).getD k #[] =
              #[(queryResultTensorMulti (F := F) params shape arities pts vals proof.unhide ch k).rows.getD
                  i #[]] := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
            simp only [hk', ↓reduceDIte, Option.getD_some]
            exact congrArg (fun r => #[r]) hget
          exact (congrArg (Array.map (Array.map m.ext.toModel)) hrow_k).trans
            (Array.map_singleton.trans (congrArg (fun r => #[r]) hqr))
        · have hsalts_eq :
              (o.openingProof : HidingProof D).salts =
              (match proof.commitPhaseOpenings[i]? with
                | some o => o.openingProof.salts
                | none => #[]) := by
            rw [ho']
          have hidx_elem :
              (Array.ofFn (n := params.numQueries) fun t =>
                ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1))[k]'(by simp [hk']) =
              idxM ⟨k, hk'⟩ >>> P.cum (i + 1) := by
            simp only [Array.getElem_ofFn, hag.index ⟨k, hk'⟩]
            rfl
          have h1 :
              saltRowsK saltK
                (Merkle.maxLogHeight
                  #[Dimensions.mk (2 ^ arities.getD i 1)
                    (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1))].toList)
                (heights #[Dimensions.mk (2 ^ arities.getD i 1)
                    (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1))])
                (o.openingProof : HidingProof D).salts
                (Array.ofFn (n := params.numQueries) fun t =>
                  ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1))
                ((Array.ofFn (n := params.numQueries) fun t =>
                  ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1))[k]'(by simp [hk'])) =
              saltRowsK saltK
                (Merkle.maxLogHeight (P.commitDims i).toList)
                (heights (P.commitDims i))
                (match proof.commitPhaseOpenings[i]? with
                  | some o => o.openingProof.salts
                  | none => #[])
                (comIdxs idxM (P.cum (i + 1)))
                (idxM ⟨k, hk'⟩ >>> P.cum (i + 1)) := by
            rw [hdims_eq, hsalts_eq, hidx_elem, ← hidx_eq]
          exact h1
      have hrestM : restorePaths H (augmentDims (P.commitDims i)) (comIdxs idxM (P.cum (i + 1)))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k)
          o.openingProof.pruned = some paths := by
        rw [← haugMap, hidx_eq, ← hdims_eq]
        exact (restorePaths_map (zkEntryK m.ext.toModel saltK) H _ _ augRows
          o.openingProof.pruned).symm.trans hrest
      have hroot_eq : (msgM (i + 1)).commitRoot = root := by
        rw [hag.msg (i + 1) (by omega)]
        simp [viewMulti, messagesMulti, hi_ar, digestsIn, hroot, FriProof.unhide]
      have hverM : Merkle.verifyOpenings H (msgM (i + 1)).commitRoot (augmentDims (P.commitDims i))
          (Array.ofFn fun t => idxM t >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k)
          paths = true := by
        rw [hroot_eq, ← haugMap, show (Array.ofFn fun t => idxM t >>> P.cum (i + 1)) =
            comIdxs idxM (P.cum (i + 1)) from rfl, hidx_eq, ← hdims_eq]
        exact (verifyOpenings_map (zkEntryK m.ext.toModel saltK) H root _ _ augRows paths).symm.trans
          hver
      exact ⟨root, o, paths, hroot, ho', hpathsSz, hrestM, hverM⟩
    · exact absurd hci (by simp)
  -- Assemble `inPaths` and `comPaths`
  let inOpt (b : Fin P.batches) : Option (Array (List D)) :=
    restorePaths H (augmentDims (P.dims b)) (inIdxs params shape idxM b.val)
      (Array.ofFn ((modelProofZk m params shape saltK proof idxM #[] #[]).inputRows b))
      (match proof.inputOpenings[b.val]? with
        | some o => o.openingProof.pruned | none => ⟨#[]⟩)
  let comOpt (i : ℕ) : Option (Array (List D)) :=
    restorePaths H (augmentDims (P.commitDims i)) (comIdxs idxM (P.cum (i + 1)))
      (Array.ofFn fun k : Fin P.queries =>
        #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
            pf0 (msgM 0) rT βM (idxM k) k i] ++ comSaltRows saltK proof P idxM i k)
      (match proof.commitPhaseOpenings[i]? with
        | some o => o.openingProof.pruned | none => ⟨#[]⟩)
  let inPaths : Array (Array (List D)) := Array.ofFn fun b : Fin P.batches => (inOpt b).getD #[]
  let comPaths : Array (Array (List D)) := Array.ofFn fun i : Fin P.rounds => (comOpt i.val).getD #[]
  refine ⟨hpowB, hsz_all, inPaths, comPaths, ?_, ?_, ?_⟩
  · refine mapM_id_eq_some_of_forallZk _ inPaths.toList (by simp [inPaths]) fun i hi => ?_
    have hi' : i < P.batches := by simpa [inPaths] using hi
    obtain ⟨_, o, paths, -, ho, -, -, hrestM, -⟩ := hinEach ⟨i, hi'⟩
    have hopt : inOpt ⟨i, hi'⟩ = some paths := by dsimp only [inOpt]; rw [ho]; exact hrestM
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Array.getElem_toList, inPaths,
      Array.getElem_ofFn, hopt, Option.getD_some]
    exact hopt
  · refine mapM_id_eq_some_of_forallZk _ comPaths.toList (by simp [comPaths]) fun i hi => ?_
    have hi' : i < P.rounds := by simpa [comPaths] using hi
    obtain ⟨_, o, paths, -, ho, -, hrestM, -⟩ := hcomEach i hi'
    have hopt : comOpt i = some paths := by dsimp only [comOpt]; rw [ho]; exact hrestM
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, comPaths,
      Array.getElem_ofFn, hopt, Option.getD_some]
    exact hopt
  · refine (P.run_verifyWithTensorHiding W Mopen (tensorCoordMulti params shape arities) f
      (modelProofZk m params shape saltK proof idxM inPaths comPaths)
      (comSaltRows saltK proof P idxM) msgM rT βM idxM).trans ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨fun b _ => ?_, ?_⟩, fun i hi => ?_⟩
    · obtain ⟨_, o, paths, -, ho, -, hpathsSz, hrestM, hverM⟩ := hinEach b
      have hopt : inOpt b = some paths := by dsimp only [inOpt]; rw [ho]; exact hrestM
      have hpaths_eq : Array.ofFn
            ((modelProofZk m params shape saltK proof idxM inPaths comPaths).inputPaths b) =
          paths := by
        refine Array.ext (by simp [hpathsSz, P, modelParamsMulti]) fun t h₁ h₂ => ?_
        simp only [Array.getElem_ofFn, modelProofZk, inPaths, Array.getD_eq_getD_getElem?,
          Array.getElem?_ofFn, b.isLt, ↓reduceDIte, Option.getD_some, hopt,
          Array.getElem?_eq_getElem h₂]
      exact (congrArg
        (Merkle.verifyOpenings H ((msgM 0).inputRoots b) (augmentDims (P.dims b))
          (Array.ofFn fun t => idxM t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList))
          (Array.ofFn ((modelProofZk m params shape saltK proof idxM inPaths comPaths).inputRows b)))
        hpaths_eq).trans hverM
    · exact (finalCheckTensor_modelProofZk m params shape saltK wf hpos hsum proof idxM
        inPaths comPaths hsz_all W Mopen (tensorCoordMulti params shape arities) msgM rT βM).mpr hfin0
    · have hi' : i < P.rounds := List.mem_range.mp hi
      obtain ⟨_, o, paths, -, ho, hpathsSz, hrestM, hverM⟩ := hcomEach i hi'
      have hopt : comOpt i = some paths := by dsimp only [comOpt]; rw [ho]; exact hrestM
      have hpaths_eq : Array.ofFn
            ((modelProofZk m params shape saltK proof idxM inPaths comPaths).commitPaths i) =
          paths := by
        refine Array.ext (by simp [hpathsSz, P, modelParamsMulti]) fun t h₁ h₂ => ?_
        simp only [Array.getElem_ofFn, modelProofZk, comPaths, Array.getD_eq_getD_getElem?,
          Array.getElem?_ofFn, hi', ↓reduceDIte, Option.getD_some, hopt,
          Array.getElem?_eq_getElem h₂]
      have hrows_eq : (Array.ofFn fun t : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                (modelProofZk m params shape saltK proof idxM inPaths comPaths)
                (msgM 0) rT βM (idxM t) t i] ++ comSaltRows saltK proof P idxM i t) =
          Array.ofFn fun t : Fin P.queries =>
            #[P.commitRowTensor W Mopen (tensorCoordMulti params shape arities)
                pf0 (msgM 0) rT βM (idxM t) t i] ++ comSaltRows saltK proof P idxM i t := by
        congr 1; funext t
        have hc := commitRowTensor_modelProofZk m params shape saltK wf hpos hsum proof idxM
          inPaths comPaths hsz_all W Mopen (tensorCoordMulti params shape arities)
          (msgM 0) rT βM (idxM t) t hi'
        exact congrArg (fun row => #[row] ++ comSaltRows saltK proof P idxM i t) hc
      exact (congrArg₂
        (Merkle.verifyOpenings H (msgM (i + 1)).commitRoot (augmentDims (P.commitDims i))
          (Array.ofFn fun t => idxM t >>> P.cum (i + 1)))
        hrows_eq hpaths_eq).trans hverM

end ExecToHiding

end CertiFri.Exec.Stark
