import CertiFriProofs.Exec.Zk.Stark.Shard

/-!
# A failing `v6-zk` check at the out-of-domain point makes the opening claims fail

The `v6-zk` counterpart of `Exec/Stark/Link.lean`, for a proof with one active
circuit (`masked proof = false`, the Endpoint 1 case): if the opened values
pass the executable `v6-zk` checks although `ZetaFailZk` holds, and `ζ` is off
the doubled cosets of the proof (`OffCosetsZk`), the opened values are not the
values of the decoded polynomials, so the opening claims (`openingClaimsZk`, of
shape `starkShapeZk`) fail.

* `claimsFail_of_zetaFailZk`: the statement.

The proof is that of `claimsFail_of_zetaFail`: every opening point is `ζ` or
the successor of `ζ` on the trace domain of its matrix
(`point_of_mem_openingClaimsZk`); off the cosets, claims that do not fail are
the values of the decoded columns (`eval_colPoly_of_not_claimsFail`); the
opened rows of the circuit are then the values of its `v6-zk` columns at `ζ`
and its successor, and the executable check of the circuit (`circuitOkZk_iff`)
is the check at `ζ` on the polynomials for the lifted circuit
(`circuitCheck_iff_eval`), which `ZetaFailZk` denies.

The private lemmas are those of `Exec/Stark/Link.lean`, restated here because
they are private there.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle Polynomial

/-! ## Lists and arrays -/

section Lists

/-- The length of a `flatMap` over an indexed list, when the length of each
part depends on the element only. -/
private theorem length_flatMap_zipIdx {α β : Type} (f : α × ℕ → List β) (g : α → ℕ)
    (h : ∀ p, (f p).length = g p.1) (l : List α) (n : ℕ) :
    ((l.zipIdx n).flatMap f).length = (l.map g).sum := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, h, ih, List.map_cons,
      List.sum_cons]

/-- An entry of an array of mapped arrays, with the empty array as default. -/
private theorem getD_map_map {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map fun row => row.map φ).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl

end Lists

section Claims

variable {EF D : Type}

/-- Nested claims have one opening point per point of their shape. -/
private theorem size_claimPoints (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    (claimPoints claims).size = (pointRefs lb (claimShape claims)).length := by
  rw [pointRefs, length_flatMap_zipIdx _ (fun mats => (mats.map (·.numPoints)).sum)
    (fun p => length_flatMap_zipIdx _ (·.numPoints) (fun q => List.length_replicate) p.1 0)]
  simp only [claimPoints, claimShape, List.size_toArray, List.length_flatMap, List.map_map,
    List.length_map, Array.length_toList, Function.comp_def]

/-- A row of rows that pass `rowsOk`. -/
private theorem getElem?_of_rowsOk {rows : Array (Array EF)} {count width p : ℕ}
    (h : rowsOk rows count width = true) (hp : p < count) :
    ∃ row, rows[p]? = some row ∧ row.size = width := by
  rw [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  have hlt : p < rows.size := h.1 ▸ hp
  exact ⟨rows[p], Array.getElem?_eq_getElem hlt, by simpa using h.2 _ (Array.getElem_mem hlt)⟩

/-- The opening of a matrix at its point number `p`. -/
private theorem matrixOpening_points {k p : ℕ} {pts : List EF} {rows : Array (Array EF)} {x : EF}
    {row : Array EF} (hx : pts[p]? = some x) (hrow : rows[p]? = some row) :
    (matrixOpening k pts rows).points[p]? = some ⟨x, row⟩ := by
  rw [matrixOpening, List.getElem?_toArray, List.getElem?_map,
    (List.getElem?_zip_eq_some (z := (x, row))).mpr ⟨hx, by rw [Array.getElem?_toList, hrow]⟩]
  rfl

end Claims

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
  {com : Compiled.Committed K D}

  {com : Compiled.Committed K D}

/-- **A row of an opened matrix holds the values of the decoded columns.** Let
every claim of the shape of nested claims be the value of the decoded
polynomial of its column at its opening point. Then the row opened at the point
number `p` of a matrix, in the model, lists the values of the decoded
polynomials of the columns of that matrix at that point. -/
private theorem opened_row [Inhabited D] (M : StarkModel F EF K) (lb : ℕ) (θ : ℝ)
    (com : Compiled.Committed K D) {claims : Array (CommitmentOpening EF D)}
    (huni : widthsUniform claims = true)
    (heval : ∀ r ∈ claimRefs lb (claimShape claims),
      (M.colPoly lb θ com ((claims.map (·.commitment)).getD r.batch default)
          (batchDims lb ((claimShape claims).getD r.batch [])) r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints claims).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues claims).getD r.valueIdx 0))
    {b mi p k w : ℕ} {root : D} {ms : Array (MatrixOpening EF)} {pts : List EF}
    {rows : Array (Array EF)} {x : EF} (hb : claims[b]? = some ⟨root, ms⟩)
    (hm : ms[mi]? = some (matrixOpening k pts rows)) (hx : pts[p]? = some x)
    (hrows : rowsOk rows pts.length w = true) :
    (rows.map fun row => row.map M.ext.toModel).getD p #[] =
      Array.ofFn (n := w) fun j =>
        (M.colPoly lb θ com root (batchDims lb ((claimShape claims).getD b [])) mi j.val
          (k + lb)).eval (M.ext.toModel x) := by
  obtain ⟨row, hrow, hsize⟩ := getElem?_of_rowsOk hrows (List.getElem?_eq_some_iff.mp hx).1
  have hpo := matrixOpening_points (k := k) hx hrow
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, hrow, Option.map_some, Option.getD_some]
  refine Array.ext (by rw [Array.size_map, Array.size_ofFn, hsize]) fun j h₁ h₂ => ?_
  have hj : j < row.size := by rwa [Array.size_map] at h₁
  obtain ⟨r, hr, hrb, hrm, hrc, hrh, hrp, hrv⟩ :=
    @exists_claimRef _ _ ⟨0⟩ lb claims huni _ _ _ _ _ _ _ hb hm hpo hj
  have hrh' : r.logHeight = k + lb := hrh
  have hrp' : (claimPoints claims).getD r.pointIdx 0 = x := hrp
  have hrv' : (claimValues claims).getD r.valueIdx 0 = row[j] := by
    rw [show (claimValues claims).getD r.valueIdx 0 = row.getD j 0 from hrv,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hcom : (claims.map (·.commitment)).getD b default = root := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, hb, Option.map_some, Option.getD_some]
  have h := heval r hr
  rw [hrb, hrm, hrc, hrh', hrp', hrv', hcom] at h
  rw [Array.getElem_map, Array.getElem_ofFn, h]

/-- With one active circuit, the `v6-zk` constraint checks are the unmasked
check of that circuit, with the mask correction of one circuit. -/
theorem circuitOkZk_of_constraintsOkZk {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} {β γ acc0 α ζ : EF}
    (h : constraintsOkZk sys proof β γ acc0 α ζ = true) (hmask : masked proof = false)
    (hn : (activeIndices proof.active).length = 1) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    circuitOkZk (sys.circuits.getD ci default) (proof.logDegrees.getD pos 0) β γ
      (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0)
      (proof.intermediateAccumulators.getD pos 0) α ζ (preprocessedRows sys proof ci)
      (proof.stage1Opened.getD pos #[]) (proof.stage2Opened.getD pos #[])
      ((proof.quotientOpened.getD pos #[]).getD 0 #[]) false
      (maskDelta (ExtensionOps.degree (F := F) (EF := EF)) 1 pos
        ((proof.stage2Opened.getD 1 #[]).getD 0 #[])) = true := by
  simp only [constraintsOkZk, List.all_eq_true] at h
  have h0 := h (ci, pos) hp
  simp only [hmask, hn] at h0
  exact h0

/-! ## The statement -/

/-- **A failing `v6-zk` check at `ζ` and passing executable checks make the
opening claims fail**, for a proof with one active circuit. Let the proof pass
the `v6-zk` shape check, and the executable `v6-zk` constraint checks pass on
its opened values for the challenges `β`, `γ`, `α`, `ζ` and the entering lookup
sum `acc0`, with `ζ` usable. Let the first domain of the opening exist in the
field, the strict margin of unique decoding hold at the height of every
committed matrix (on the doubled domains), and `ζ` be off the doubled cosets of
the proof. If, for the polynomials the committed columns decode to, the check
at `ζ` fails for the circuit, then the `v6-zk` opening claims of the proof,
read from the committed rows `com`, fail. -/
theorem claimsFail_of_zetaFailZk [Inhabited D] {InputProof CommitProof : Type}
    (hfixed : sys.FixedOk) {zp : ZkParams} (proof : Proof F EF D InputProof CommitProof)
    (hshape : shapeOkZk zp sys proof = true) (hmask : masked proof = false)
    (β γ acc0 α ζ : EF)
    (hcheck : constraintsOkZk sys proof β γ acc0 α ζ = true)
    (hzeta : zetaOkZk sys proof ζ = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active
        proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hmargin : ∀ m ∈ (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active
        proof.logDegrees).flatten,
      StrictMargin (M.coset (m.logDegree + sys.fri.logBlowup)) (2 ^ m.logDegree) θ)
    (hoff : OffCosetsZk M sys zp.randomizerWidth proof.active proof.logDegrees
      (M.ext.toModel ζ))
    (hfail : ZetaFailZk M sys θ zp.randomizerWidth com proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
      (M.ext.toModel γ) (M.ext.toModel acc0) (proof.intermediateAccumulators.map M.ext.toModel)
      (M.ext.toModel α) (M.ext.toModel ζ)) :
    PcsRbr.ClaimsFail
      (modelParams M.toFieldModel sys.fri
        (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees)
          (firstMessage ((openingClaimsZk sys proof ζ).map (·.commitment))
            (claimPoints (openingClaimsZk sys proof ζ))
            (claimValues (openingClaimsZk sys proof ζ))))
        com) := by
  by_contra hnf
  have hspec := shapeOkZk_spec hshape
  have hn1 : (activeIndices proof.active).length = 1 := by
    have hm := hmask
    simp only [masked, decide_eq_false_iff_not, not_lt] at hm
    have := hspec.2.2.2.1
    omega
  have hsh : claimShape (openingClaimsZk sys proof ζ) =
      starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees := by
    rw [claimShape_openingClaimsZk sys proof hshape hmask ζ, M.degree_eq]
  have huni := widthsUniform_openingClaimsZk sys proof hshape hmask ζ
  have hpoint : ∀ r ∈ claimRefs sys.fri.logBlowup
      (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees),
      M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0) ∉
        M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs sys.fri.logBlowup (openingClaimsZk sys proof ζ) hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈
        (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees).flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hm' := hoff _ hmem
    rw [hpt, hh]
    rcases point_of_mem_openingClaimsZk sys proof ζ hmask hc hm hpo with h | h
    · rw [h]
      exact hm'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]
      exact hm'.2
  have heval : ∀ r ∈ claimRefs sys.fri.logBlowup (claimShape (openingClaimsZk sys proof ζ)),
      (M.colPoly sys.fri.logBlowup θ com
          (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims sys.fri.logBlowup
            ((claimShape (openingClaimsZk sys proof ζ)).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues (openingClaimsZk sys proof ζ)).getD r.valueIdx 0) := by
    rw [hsh]
    intro r hr
    exact eval_colPoly_of_not_claimsFail M sys.fri _ htwo _ _ _ com
      (by rw [← hsh]; exact size_claimPoints _ _) hfinal hmargin hpoint hnf hr
  -- The circuit whose check at `ζ` fails.
  obtain ⟨⟨ci, pos⟩, hp, hne⟩ := hfail
  refine hne ?_
  dsimp only
  set k := proof.logDegrees.getD pos 0
  set c := sys.circuits.getD ci default
  set cols := shardColsZk M sys θ zp.randomizerWidth com proof.active proof.logDegrees
    proof.stage1Commit proof.stage2Commit proof.quotientCommit pos ci with hcols
  obtain ⟨hci, hnoCommit, hrows1, hrows2, hrowsPre, hrowsQ, -, -, -, -⟩ := shapeOkZk_active hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :=
    openingClaimsZk_traces sys proof ζ hmask hp
  have hpos : pos < (activeIndices proof.active).length :=
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
  -- The generator of the trace domain.
  have hktwo : k ≤ TwoAdicOps.twoAdicity (F := F) := by
    have hmem : (⟨k + 1, c.mainWidth, 2⟩ : MatrixShape) ∈
        (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active
          proof.logDegrees).flatten := by
      rw [starkShapeZk, List.flatten_append, List.flatten_cons]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨⟨k, c.mainWidth, 2⟩, List.mem_map.mpr ⟨(ci, pos), hp, rfl⟩, rfl⟩))
    have h : k + 1 + sys.fri.logBlowup ≤ _ := CertiFri.Exec.le_logMaxHeight hmem
    omega
  have hprim := M.generator k hktwo
  have hnext : M.ext.toModel (nextPoint (F := F) k ζ) = M.ext.toModel ζ * M.gen k := by
    rw [nextPoint, M.ext.map_mul, M.embed]
    rfl
  -- The opened rows are the values of the columns at `ζ` and at its successor.
  have hmain : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.mainWidth) fun j => (cols.main j.val).eval (M.ext.toModel x) := by
    intro p x hx
    have h := opened_row M sys.fri.logBlowup θ com huni heval hb0 hm0 hx hrows1
    rwa [hsh] at h
  have hs2 : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage2Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.stage2Width) fun j => (cols.stage2 j.val).eval (M.ext.toModel x) := by
    intro p x hx
    have h := opened_row M sys.fri.logBlowup θ com huni heval hb1 hm1 hx hrows2
    rwa [hsh] at h
  have hpre : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.preprocessedWidth) fun j =>
          (cols.pre j.val).eval (M.ext.toModel x) := by
    intro p x hx
    by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : c.preprocessedWidth = 0 := hfixed ci (by rw [hnone]; rfl)
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, getD_map_map, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none, Array.map_empty]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun i h₁ _ => absurd h₁ (Nat.not_lt_zero i)
    · rcases hroot : sys.preprocessedCommit with _ | root
      · exact absurd (hnoCommit hroot) hnone
      · obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed sys proof ζ hmask hroot hp hci hnone
        have h := opened_row M sys.fri.logBlowup θ com huni heval hb3 hm3 hx (hrowsPre hnone)
        rw [hsh] at h
        rw [h, hcols]
        simp only [shardColsZk, hroot]
        rfl
  have hquot : ∀ i < c.zkLift.quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD pos #[]).getD 0 #[]).map M.ext.toModel).getD i 0 =
        (cols.quotient i).eval (M.ext.toModel ζ) := by
    intro i hi
    rw [quotientDegree_zkLift] at hi
    have h := opened_row M sys.fri.logBlowup θ com huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := 2 * c.quotientDegreeZk * M.extData.d) rfl (by rw [M.degree_eq]; exact hrowsQ)
    rw [hsh, getD_map_map] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi]
    rfl
  -- The executable check is the check on these values.
  have hpos0 : pos = 0 := by omega
  have hmd : ∀ j < M.extData.d, M.ext.toModel ((maskDelta (ExtensionOps.degree (F := F) (EF := EF))
      1 pos ((proof.stage2Opened.getD 1 #[]).getD 0 #[])).getD j 0) = 0 := by
    rw [hpos0]
    exact toModel_maskDelta_one M _ _
  have hcirc := (circuitOkZk_iff M _ _ _ _ _ _ _ _ _ _ _ _ _ hmd).mp
    (circuitOkZk_of_constraintsOkZk hcheck hmask hn1 hp)
  have key := (circuitCheck_iff_eval M.base.toModel M.extData c.zkLift hprim.pow_eq_one
    (hprim.ne_zero (pow_ne_zero _ two_ne_zero)) _ _ _ _ _
    ((zetaOk_model M proof ζ (Bool.and_eq_true_iff.mp hzeta).1).2 pos hpos) cols (hpre 0 ζ rfl)
    (by have h := hpre 1 _ rfl; rwa [hnext] at h) (hmain 0 ζ rfl)
    (by have h := hmain 1 _ rfl; rwa [hnext] at h) (hs2 0 ζ rfl)
    (by have h := hs2 1 _ rfl; rwa [hnext] at h) hquot).mp hcirc
  have hpub : shardPublics M (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) pos =
      M.extData.publics (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0))
        (M.ext.toModel (proof.intermediateAccumulators.getD pos 0)) := by
    rw [shardPublics, accIn, accOut, toModel_getD_array_map, toModel_getD_array_map,
      apply_ite M.ext.toModel]
  rw [hpub]
  exact key

end CertiFri.Exec.Stark
