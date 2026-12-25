import CryptixProofs.CertiFRI.Exec.Stark.OneShardOpenDefs
import CryptixProofs.CertiFRI.Exec.Stark.PrunedTensor

/-!
# Opening-selected members of the shard ball: the link to the opening claims

If the opening claims of a single-shard proof do not fail jointly (`¬ ClaimsFailJoint`), one dense
set of the first domain decodes every committed column; the decoded tuple lies in the shard ball and
takes the values the proof opens at `ζ` (`OpensTo`). The executable checks `constraintsOk` and
`zetaOk` then say that every tuple taking the opened values satisfies the identity at `ζ`.

## Main results

* `exists_opensTo_of_not_claimsFailJoint`: `¬ ClaimsFailJoint` gives a member of the shard ball
  with quotients that opens to the values of the proof.
* `not_circZFail_of_opensTo`: under `constraintsOk` and `zetaOk`, no tuple that opens to the
  values of the proof fails the identity at `ζ`.
* `opensTo_congr`, `opensTo_withPaths`: `OpensTo` depends on the opened values only.
* `not_claimsFailJoint_of_not_claimsFailJointMulti`,
  `not_claimsFailJoint_pcsMsg_of_not_claimsFailJointMulti`: the multi-arity bridge, read
  contrapositively.
* `not_claimsFailJoint_openingClaims_of_pcsMsg`: the claims of round `0` of the opening protocol of
  a shard are those of the opening claims of a proof that matches the shard.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

/-! ## Helpers on the opening claims of a proof -/

section Helpers

variable {M : StarkModel F EF K} {sys : System F D}

private theorem length_flatMap_zipIdxO {α β : Type} (f : α × ℕ → List β) (g : α → ℕ)
    (h : ∀ p, (f p).length = g p.1) (l : List α) (n : ℕ) :
    ((l.zipIdx n).flatMap f).length = (l.map g).sum := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, h, ih, List.map_cons,
      List.sum_cons]

omit [FieldOps EF] [Inhabited D] in
private theorem size_claimPointsO (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    (claimPoints claims).size = (pointRefs lb (claimShape claims)).length := by
  rw [pointRefs, length_flatMap_zipIdxO _ (fun mats => (mats.map (·.numPoints)).sum)
    (fun p => length_flatMap_zipIdxO _ (·.numPoints) (fun q => List.length_replicate) p.1 0)]
  simp only [claimPoints, claimShape, List.size_toArray, List.length_flatMap, List.map_map,
    List.length_map, Array.length_toList, Function.comp_def]

private theorem getElem?_map_zipIdxO {α β : Type} (f : α × ℕ → β) {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : (l.zipIdx.map f).toArray[i]? = some (f (a, i)) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
    List.mem_zipIdx_iff_getElem?.mp h, Option.map_some, Option.map_some, Nat.zero_add]

private theorem getElem?_filterMapO {α β : Type} (f : α → Option β) {l : List α} {i : ℕ} {a : α}
    {y : β} (ha : l[i]? = some a) (hy : f a = some y) :
    (l.filterMap f)[((l.take i).filter fun c => (f c).isSome).length]? = some y := by
  induction l generalizing i with
  | nil => cases ha
  | cons b l ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at ha
      rw [ha, List.filterMap_cons_some hy]; rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at ha
      rw [List.take_succ_cons]
      cases hb : f b with
      | none =>
        rw [List.filterMap_cons_none hb, List.filter_cons_of_neg (by rw [hb]; simp)]
        exact ih ha
      | some z =>
        rw [List.filterMap_cons_some hb, List.filter_cons_of_pos (by rw [hb]; rfl),
          List.length_cons, List.getElem?_cons_succ]
        exact ih ha

private theorem idxOf?_of_mem_zipIdxO {l : List ℕ} (hl : l.Nodup) {a i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : l.idxOf? a = some i := by
  have hi := List.mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simpa using hget, fun j hji => ?_⟩
  have hne : l[j] ≠ l[i] := fun e => by
    have := (List.Nodup.getElem_inj_iff hl).mp e; omega
  simpa [hget] using hne

private theorem getElem?_filterMap_rangeO {β : Type} (f : ℕ → Option β) (q : ℕ → Bool)
    (hq : ∀ c, (f c).isSome = q c) {n i : ℕ} (hi : i < n) {y : β} (hy : f i = some y) :
    ((List.range n).filterMap f)[((List.range i).filter q).length]? = some y := by
  have h := getElem?_filterMapO f (List.getElem?_range hi) hy
  rwa [List.take_range, min_eq_left hi.le, show (fun c => (f c).isSome) = q from funext hq] at h

private theorem getD_map_mapO {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map fun row => row.map φ).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl

omit [TwoAdicOps F] [Inhabited D] in
private theorem shapeOk_activeO {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOk sys proof = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    ci < sys.circuits.size ∧
      (sys.preprocessedCommit = none → sys.preprocessedIndices.getD ci none = none) ∧
      rowsOk (proof.stage1Opened.getD pos #[]) 2 (sys.circuits.getD ci default).mainWidth = true ∧
      rowsOk (proof.stage2Opened.getD pos #[]) 2 (sys.circuits.getD ci default).stage2Width = true ∧
      (sys.preprocessedIndices.getD ci none ≠ none →
        rowsOk (preprocessedRows sys proof ci) 2
          (sys.circuits.getD ci default).preprocessedWidth = true) ∧
      rowsOk (proof.quotientOpened.getD pos #[]) 1
        ((sys.circuits.getD ci default).quotientDegree *
          ExtensionOps.degree (F := F) (EF := EF)) = true := by
  rw [Stark.shapeOk] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, -⟩, -⟩, hcommit⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hact⟩ := h
  have hact' := List.all_eq_true.mp hact (ci, pos) hp
  simp only [Bool.and_eq_true] at hact'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h1⟩, h2⟩, hpre⟩, hq⟩ := hact'
  refine ⟨?_, fun hnone => ?_, h1, h2, fun hsome => ?_, hq⟩
  · have hmem : ci ∈ activeIndices proof.active :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    rw [← beq_iff_eq.mp hsize]
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  · rw [hnone] at hcommit
    have hlen : (List.filter Option.isSome sys.preprocessedIndices.toList).length = 0 := by
      simpa using hcommit
    rw [Array.getD_eq_getD_getElem?]
    rcases hget : sys.preprocessedIndices[ci]? with _ | a
    · rfl
    · have ha := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen) a
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))
      rw [Option.getD_some]; simpa using ha
  · rcases (Bool.or_eq_true _ _).mp hpre with hn | hr
    · exact absurd (Option.isNone_iff_eq_none.mp hn) hsome
    · exact hr

omit [Inhabited D] in
private theorem openingClaims_tracesO {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    (∃ ms, (openingClaims sys proof ζ)[0]? = some ⟨proof.stage1Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage1Opened.getD pos #[]))) ∧
      (∃ ms, (openingClaims sys proof ζ)[1]? = some ⟨proof.stage2Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage2Opened.getD pos #[]))) ∧
      ∃ ms, (openingClaims sys proof ζ)[2]? = some ⟨proof.quotientCommit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0) [ζ]
          (proof.quotientOpened.getD pos #[])) :=
  ⟨⟨_, (Array.getElem?_append_left (show 0 < 3 by omega)).trans rfl, getElem?_map_zipIdxO _ hp⟩,
    ⟨_, (Array.getElem?_append_left (show 1 < 3 by omega)).trans rfl, getElem?_map_zipIdxO _ hp⟩,
    ⟨_, (Array.getElem?_append_left (show 2 < 3 by omega)).trans rfl, getElem?_map_zipIdxO _ hp⟩⟩

omit [Inhabited D] in
private theorem openingClaims_fixedO {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) {root : D}
    (hroot : sys.preprocessedCommit = some root) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) (hci : ci < sys.circuits.size)
    (hsome : sys.preprocessedIndices.getD ci none ≠ none) :
    ∃ ms, (openingClaims sys proof ζ)[3]? = some ⟨root, ms⟩ ∧
      ms[fixedRank sys ci]? = some (matrixOpening (proof.logDegrees.getD pos 0)
        [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
        (preprocessedRows sys proof ci)) := by
  have hidx : (activeIndices proof.active).idxOf? ci = some pos :=
    idxOf?_of_mem_zipIdxO (List.Nodup.filter _ List.nodup_range) hp
  have key : ∀ a b c d : CommitmentOpening EF D, (#[a, b, c] ++ #[d])[3]? = some d :=
    fun _ _ _ _ => rfl
  simp only [openingClaims, hroot]
  refine ⟨_, key _ _ _ _, ?_⟩
  rw [List.getElem?_toArray]
  refine getElem?_filterMap_rangeO _ _ (fun c => ?_) hci ?_
  · rcases sys.preprocessedIndices.getD c none with _ | slot
    · rfl
    · cases List.idxOf? c (activeIndices proof.active) <;> rfl
  · rw [ite_eq_right (by rw [Option.isNone_iff_eq_none]; exact hsome), hidx]

omit [Inhabited D] in
private theorem circWord_pre_eqO {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot root : D} {ci pos j : ℕ}
    (hroot : sys.preprocessedCommit = some root)
    (hj : j < (sys.circuits.getD ci default).preprocessedWidth) :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos) j =
      M.colWord com root
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 3 []))
        (fixedRank sys ci) j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  simp only [circWord, hj, ↓reduceIte, hroot]

omit [Inhabited D] in
private theorem circWord_main_eqO {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {ci pos j : ℕ}
    (hj : j < (sys.circuits.getD ci default).mainWidth) :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos)
        ((sys.circuits.getD ci default).preprocessedWidth + j) =
      M.colWord com stage1
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 0 []))
        pos j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  have h1 : ¬ (sys.circuits.getD ci default).preprocessedWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth := by omega
  have h2 : (sys.circuits.getD ci default).preprocessedWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth := by omega
  simp only [circWord, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

omit [Inhabited D] in
private theorem circWord_stage2_eqO {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {ci pos j : ℕ}
    (hj : j < (sys.circuits.getD ci default).stage2Width) :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos)
        ((sys.circuits.getD ci default).preprocessedWidth +
          (sys.circuits.getD ci default).mainWidth + j) =
      M.colWord com stage2
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 1 []))
        pos j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  have h1 : ¬ (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth := by omega
  have h2 : ¬ (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j <
      (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth := by omega
  have h3 : (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j < w12 (sys.circuits.getD ci default) := by
    unfold w12; omega
  have h : (sys.circuits.getD ci default).preprocessedWidth +
      (sys.circuits.getD ci default).mainWidth + j - (sys.circuits.getD ci default).preprocessedWidth -
        (sys.circuits.getD ci default).mainWidth = j := by omega
  simp only [circWord, h1, h2, h3, ↓reduceIte, h]

omit [Inhabited D] in
private theorem circWord_quot_eqO {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {ci pos j : ℕ} :
    circWord M sys com active logDegrees stage1 stage2 quot (ci, pos)
        (w12 (sys.circuits.getD ci default) + j) =
      M.colWord com quot
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 2 []))
        pos j (logDegrees.getD pos 0 + sys.fri.logBlowup) := by
  have h1 : ¬ w12 (sys.circuits.getD ci default) + j <
      (sys.circuits.getD ci default).preprocessedWidth := by unfold w12; omega
  have h2 : ¬ w12 (sys.circuits.getD ci default) + j <
      (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth := by unfold w12; omega
  have h3 : ¬ w12 (sys.circuits.getD ci default) + j < w12 (sys.circuits.getD ci default) := by
    omega
  simp only [circWord, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

end Helpers

/-! ## A member of the ball that opens to the proof -/

section Exists

variable {M : StarkModel F EF K} {sys : System F D}

/-- **`¬ ClaimsFailJoint` selects a member of the shard ball by the openings.**
If the opening claims of a proof at `ζ` do not fail jointly, the tuple decoded from the dense set
of the first domain on which the claims hold lies in the shard ball with quotients and takes the
values the proof opens at `ζ` and its successors. -/
theorem exists_opensTo_of_not_claimsFailJoint {InputProof CommitProof : Type}
    {θ : ℝ} {com : Compiled.Committed K D} (hfixed : sys.FixedOk)
    (proof : Proof F EF D InputProof CommitProof) (hshape : shapeOk sys proof = true) (ζ : EF)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hoff : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hnf : ¬ ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaims sys proof ζ).map (·.commitment))
            (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))))
        com)) :
    ∃ W : ShardTuple sys proof.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W ∧
      OpensTo M sys proof.active proof.logDegrees proof ζ W := by
  set shape := starkShape sys M.extData.d proof.active proof.logDegrees
  set H := logMaxHeight sys.fri.logBlowup shape
  have hsh : claimShape (openingClaims sys proof ζ) = shape := by
    dsimp only [shape]
    rw [claimShape_openingClaims sys proof hshape ζ, M.degree_eq]
  have huni := widthsUniform_openingClaims sys proof hshape ζ
  have hpoint : ∀ r ∈ claimRefs sys.fri.logBlowup shape,
      M.ext.toModel ((claimPoints (openingClaims sys proof ζ)).getD r.pointIdx 0) ∉
        M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs sys.fri.logBlowup (openingClaims sys proof ζ) hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ shape.flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hm' := hoff _ hmem
    rw [hpt, hh]
    rcases point_of_mem_openingClaims sys proof ζ hc hm hpo with h | h
    · rw [h]; exact hm'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]; exact hm'.2
  have hsz : (claimPoints (openingClaims sys proof ζ)).size =
      (pointRefs sys.fri.logBlowup shape).length := by
    rw [← hsh]; exact size_claimPointsO _ _
  obtain ⟨A, Pf, hAsub, hAcard, hPf, hagree⟩ :=
    exists_jointDecoder_of_not_claimsFailJoint M (com := com) sys.fri shape htwo hθρ _ _ _
      hsz hfinal hpoint hnf
  have heval : ∀ r ∈ claimRefs sys.fri.logBlowup (claimShape (openingClaims sys proof ζ)),
      (Pf (((openingClaims sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims sys.fri.logBlowup ((claimShape (openingClaims sys proof ζ)).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints (openingClaims sys proof ζ)).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues (openingClaims sys proof ζ)).getD r.valueIdx 0) := by
    rw [hsh]; exact fun r hr => (hagree r hr).2
  let W₀ : ShardTuple sys proof.active (fun c => w12 c + qwOf M c) K := fun i j =>
    let ci := (activeIndices proof.active)[i]
    let k := proof.logDegrees.getD i.val 0
    let gap := H - (k + sys.fri.logBlowup)
    decodeOnSet ((A.image fun a => a ^ 2 ^ gap).image (M.shift * ·)) (2 ^ k)
      (circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (ci, i.val) j.val)
  have hPfk : ∀ (i : Fin (activeIndices proof.active).length) root dims mi col,
      Pf root dims mi col (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup) =
      decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup))).image (M.shift * ·))
        (2 ^ proof.logDegrees.getD i.val 0)
        (M.colWord com root dims mi col (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup)) := by
    intro i root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  -- Every column of every active circuit is named by a claim at that circuit's height.
  have hcolClaim : ∀ (i : Fin (activeIndices proof.active).length)
      (j : Fin (w12 (sys.circuits.getD (activeIndices proof.active)[i] default) +
        qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default))),
      ∃ r ∈ claimRefs sys.fri.logBlowup shape,
        r.logHeight = proof.logDegrees.getD i.val 0 + sys.fri.logBlowup ∧
        circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
            proof.quotientCommit ((activeIndices proof.active)[i], i.val) j.val =
          M.colWord com (((openingClaims sys proof ζ).map (·.commitment)).getD r.batch default)
            (batchDims sys.fri.logBlowup (shape.getD r.batch [])) r.matrix r.col r.logHeight := by
    intro i ⟨j, hj⟩
    dsimp only
    set ci := (activeIndices proof.active)[i]
    set pos := i.val
    have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    obtain ⟨hci, hnoCommit, hrows1, hrows2, hrowsPre, hrowsQ⟩ := shapeOk_activeO hshape hp
    obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ := openingClaims_tracesO sys proof ζ hp
    have hqw : (sys.circuits.getD ci default).quotientDegree *
        ExtensionOps.degree (F := F) (EF := EF) = qwOf M (sys.circuits.getD ci default) := by
      rw [qwOf, M.degree_eq]
    by_cases h1 : j < (sys.circuits.getD ci default).preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn; have hw : (sys.circuits.getD ci default).preprocessedWidth = 0 :=
          hfixed ci (by rw [hn]; rfl); omega
      obtain ⟨root, hroot⟩ : ∃ root, sys.preprocessedCommit = some root := by
        cases hpc : sys.preprocessedCommit with
        | none => exact absurd (hnoCommit hpc) hsome
        | some root => exact ⟨root, rfl⟩
      obtain ⟨ms3, hb3, hm3⟩ := openingClaims_fixedO sys proof ζ hroot hp hci hsome
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb3
        hm3 (p := 0) (x := ζ) rfl (hrowsPre hsome) h1
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      rw [circWord_pre_eqO hroot h1, hcom, hrb, hrm, hrc, hrh]
    by_cases h2 : j < (sys.circuits.getD ci default).preprocessedWidth +
        (sys.circuits.getD ci default).mainWidth
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb0
        hm0 (p := 0) (x := ζ) (j := j - (sys.circuits.getD ci default).preprocessedWidth) rfl
        hrows1 (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hj' : j = (sys.circuits.getD ci default).preprocessedWidth +
          (j - (sys.circuits.getD ci default).preprocessedWidth) := by omega
      conv_lhs => rw [hj']
      rw [circWord_main_eqO (by omega), hcom, hrb, hrm, hrc, hrh]
    by_cases h3 : j < w12 (sys.circuits.getD ci default)
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb1
        hm1 (p := 0) (x := ζ) (j := j - (sys.circuits.getD ci default).preprocessedWidth -
          (sys.circuits.getD ci default).mainWidth) rfl hrows2 (by unfold w12 at h3; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hj' : j = (sys.circuits.getD ci default).preprocessedWidth +
          (sys.circuits.getD ci default).mainWidth +
            (j - (sys.circuits.getD ci default).preprocessedWidth -
              (sys.circuits.getD ci default).mainWidth) := by omega
      conv_lhs => rw [hj']
      rw [circWord_stage2_eqO (by unfold w12 at h3; omega), hcom, hrb, hrm, hrc, hrh]
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb2
        hm2 (p := 0) (x := ζ) (j := j - w12 (sys.circuits.getD ci default)) rfl hrowsQ
        (by rw [hqw]; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hj' : j = w12 (sys.circuits.getD ci default) + (j - w12 (sys.circuits.getD ci default)) :=
        by omega
      conv_lhs => rw [hj']
      rw [circWord_quot_eqO, hcom, hrb, hrm, hrc, hrh]
  have hball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (fun c => w12 c + qwOf M c) W₀ := by
    refine ⟨fun i j => degree_decodeOnSet_lt _ _ _, A, hAsub, hAcard, fun a ha i j => ?_⟩
    obtain ⟨r, hr, hrh, hword⟩ := hcolClaim i j
    have h1 := (hagree r hr).1 a ha
    have hPfr : Pf (((openingClaims sys proof ζ).map (·.commitment)).getD r.batch default)
        (batchDims sys.fri.logBlowup (shape.getD r.batch [])) r.matrix r.col r.logHeight =
          W₀ i j := by
      rw [hPf, hrh, Nat.add_sub_cancel]
      simpa only [W₀, hrh] using congrArg
        (decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + sys.fri.logBlowup))).image (M.shift * ·))
          (2 ^ proof.logDegrees.getD i.val 0)) hword.symm
    rw [hPfr, hrh] at h1
    rw [hrh] at hword
    dsimp only
    rw [congrFun hword _]
    exact h1
  refine ⟨W₀, hball, fun i => ?_⟩
  set ci := (activeIndices proof.active)[i]
  set pos := i.val
  have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices proof.active) i
  obtain ⟨hci, hnoCommit, hrows1, hrows2, hrowsPre, hrowsQ⟩ := shapeOk_activeO hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ := openingClaims_tracesO sys proof ζ hp
  refine ⟨fun p x hx => ?_, fun p x hx => ?_, fun p x hx => ?_, fun j hj => ?_⟩
  · by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : (sys.circuits.getD ci default).preprocessedWidth = 0 :=
        hfixed ci (by rw [hnone]; rfl)
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, getD_map_mapO, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none, Array.map_empty]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun j h₁ _ => absurd h₁ (Nat.not_lt_zero j)
    · rcases hroot : sys.preprocessedCommit with _ | root
      · exact absurd (hnoCommit hroot) hnone
      · obtain ⟨ms3, hb3, hm3⟩ := openingClaims_fixedO sys proof ζ hroot hp hci hnone
        rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb3 hm3 hx (hrowsPre hnone), hsh]
        refine Array.ext (by simp; rfl) fun j h₁ _ => ?_
        have hj : j < (sys.circuits.getD ci default).preprocessedWidth := by simpa using h₁
        rw [Array.getElem_ofFn, Array.getElem_ofFn,
          colsOfTuple_pre _ _ _ hj (by dsimp only [ci, w12] at hj ⊢; omega), hPfk i]
        dsimp only [W₀]
        rw [circWord_pre_eqO hroot hj]
  · rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb0 hm0 hx hrows1, hsh]
    refine Array.ext (by simp; rfl) fun j h₁ _ => ?_
    have hj : j < (sys.circuits.getD ci default).mainWidth := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_main _ _ _ hj (by dsimp only [ci, w12] at hj ⊢; omega), hPfk i]
    dsimp only [W₀]
    rw [circWord_main_eqO hj]
  · rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb1 hm1 hx hrows2, hsh]
    refine Array.ext (by simp; rfl) fun j h₁ _ => ?_
    have hj : j < (sys.circuits.getD ci default).stage2Width := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_stage2 _ _ _ hj (by dsimp only [ci, w12] at hj ⊢; omega), hPfk i]
    dsimp only [W₀]
    rw [circWord_stage2_eqO hj]
  · have h := opened_rowWith M sys.fri.logBlowup Pf huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := (sys.circuits.getD ci default).quotientDegree * M.extData.d) rfl
      (by rw [M.degree_eq]; exact hrowsQ)
    rw [getD_map_mapO] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some,
      hsh, colsOfTuple_quotient _ _ _ (show j < qwOf M (sys.circuits.getD ci default) from hj)
        (by
          have : j < qwOf M (sys.circuits.getD ci default) := hj
          dsimp only [ci, w12] at this ⊢; omega), hPfk i]
    dsimp only [W₀]
    rw [circWord_quot_eqO]

end Exists

/-! ## Members that open to the proof satisfy the identity at `ζ` -/

section NotZFail

variable {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] in
/-- **A tuple that opens to the proof satisfies the identity at `ζ`.**
If the executable checks `constraintsOk` and `zetaOk` pass, every tuple whose columns take the
opened values at `ζ` and its successor passes the check at `ζ` for every active circuit. -/
theorem not_circZFail_of_opensTo {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (β γ acc0 α ζ : EF)
    (hcheck : constraintsOk sys proof β γ acc0 α ζ = true) (hzeta : zetaOk proof ζ = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (W : ShardTuple sys proof.active (fun c => w12 c + qwOf M c) K)
    (hW : OpensTo M sys proof.active proof.logDegrees proof ζ W) :
    ∀ i : Fin (activeIndices proof.active).length,
      ¬ CircZFail M sys proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) ((activeIndices proof.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (W i))
        (M.ext.toModel α) (M.ext.toModel ζ) := by
  intro i hzi
  obtain ⟨hpre, hmain, hs2, hquot⟩ := hW i
  set ci := (activeIndices proof.active)[i]
  set pos := i.val
  have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices proof.active) i
  have hktwo : proof.logDegrees.getD pos 0 + sys.fri.logBlowup ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  have hprim := M.generator (proof.logDegrees.getD pos 0) ((Nat.le_add_right _ _).trans hktwo)
  have hnext : M.ext.toModel (nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ) =
      M.ext.toModel ζ * M.gen (proof.logDegrees.getD pos 0) := by
    rw [nextPoint, M.ext.map_mul, M.embed]; rfl
  have hcirc := (circuitOk_iff M _ _ _ _ _ _ _ _ _ _ _ _).mp
    (List.all_eq_true.mp hcheck (ci, pos) hp)
  have key := (circuitCheck_iff_eval M.base.toModel M.extData (sys.circuits.getD ci default)
    hprim.pow_eq_one (hprim.ne_zero (pow_ne_zero _ two_ne_zero)) _ _ _ _ _
    ((zetaOk_model M proof ζ hzeta).2 pos i.isLt)
    (colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default)) (W i))
    (hpre 0 ζ rfl) (by have h := hpre 1 _ rfl; rwa [hnext] at h) (hmain 0 ζ rfl)
    (by have h := hmain 1 _ rfl; rwa [hnext] at h) (hs2 0 ζ rfl)
    (by have h := hs2 1 _ rfl; rwa [hnext] at h) hquot).mp hcirc
  have hpub : shardPublics M (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) pos =
      M.extData.publics (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0))
        (M.ext.toModel (proof.intermediateAccumulators.getD pos 0)) := by
    rw [shardPublics, accIn, accOut, toModel_getD_array_map, toModel_getD_array_map,
      apply_ite M.ext.toModel]
  unfold CircZFail at hzi
  dsimp only at hzi
  rw [hpub] at hzi
  exact hzi key

end NotZFail

/-! ## `OpensTo` depends on the opened values only -/

section Congr

variable (M : StarkModel F EF K) (sys : System F D)

omit [DecidableEq K] in
/-- **`OpensTo` depends on the opened values only**: two proofs (with any opening proofs) that
open the same fixed, main, lookup and quotient rows select the same tuples. -/
theorem opensTo_congr {InputProof CommitProof InputProof' CommitProof' : Type}
    (active : Array Bool) (logDegrees : Array ℕ)
    (proof : Proof F EF D InputProof CommitProof) (proof' : Proof F EF D InputProof' CommitProof')
    (h0 : proof.preprocessedOpened = proof'.preprocessedOpened)
    (h1 : proof.stage1Opened = proof'.stage1Opened) (h2 : proof.stage2Opened = proof'.stage2Opened)
    (h3 : proof.quotientOpened = proof'.quotientOpened) (ζ : EF)
    (W : ShardTuple sys active (fun c => w12 c + qwOf M c) K) :
    OpensTo M sys active logDegrees proof ζ W ↔ OpensTo M sys active logDegrees proof' ζ W := by
  have hrows : ∀ ci, preprocessedRows sys proof ci = preprocessedRows sys proof' ci := by
    intro ci
    unfold preprocessedRows
    rw [h0]
  simp only [OpensTo, hrows, h1, h2, h3]

omit [DecidableEq K] [Inhabited D] in
/-- Replacing the pruned Merkle proofs of a proof by explicit paths keeps the tuples it selects. -/
theorem opensTo_withPaths [Inhabited D] (active : Array Bool) (logDegrees : Array ℕ)
    (proof : Proof F EF D (Cryptix.CertiFRI.P3.PrunedPaths D) (Cryptix.CertiFRI.P3.PrunedPaths D)) (inPaths comPaths : Array (Array (List D)))
    (ζ : EF) (W : ShardTuple sys active (fun c => w12 c + qwOf M c) K) :
    OpensTo M sys active logDegrees (proof.withPaths inPaths comPaths) ζ W ↔
      OpensTo M sys active logDegrees proof ζ W :=
  opensTo_congr M sys active logDegrees _ _ rfl rfl rfl rfl ζ W

end Congr

/-! ## The multi-arity bridge, contrapositively -/

section Multi

/-- **`¬ ClaimsFailJointMulti → ¬ ClaimsFailJoint`** for any valid multi-arity schedule. -/
theorem not_claimsFailJoint_of_not_claimsFailJointMulti
    (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (wf : WellFormed m params shape) (hvalid : scheduleValid params shape arities = true)
    (raw : RawMsg F EF D) (com : Compiled.Committed K D) {θ : ℝ}
    (hpos : ∀ a ∈ arities, 0 < a) (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    (h : ¬ ClaimsFailJointMulti (modelParamsMulti m params shape arities wf hpos hsum).ldt
      (modelParamsMulti m params shape arities wf hpos hsum).shift θ
      ((modelParamsMulti m params shape arities wf hpos hsum).claims
        (viewMulti m params shape arities raw) com)) :
    ¬ ClaimsFailJoint (modelParams m params shape wf).ldt
      (modelParams m params shape wf).shift θ
      ((modelParams m params shape wf).claims (view m params shape raw) com) :=
  fun hb => h (claimsFailJointMulti_of_claimsFailJoint m params shape arities wf hvalid raw com
    hpos hsum hb)

variable [DecidableEq D] {M : StarkModel F EF K} {sys : System F D}
  {fslots slots width : ℕ} {msgs : List (IMsg F EF D K)}

/-- **The multi-arity bridge for the round-`0` message of a shard**, contrapositively: if the
claims of the multi-arity opening protocol of a shard with a non-empty shape do not fail jointly,
neither do those of the binary one. -/
theorem not_claimsFailJoint_pcsMsg_of_not_claimsFailJointMulti {θ : ℝ}
    (hcap : 0 < sys.fri.maxLogArity) {v : ShardView F EF D K} (hs : SupportedJ M sys v)
    (hfl : (v.shape M sys).flatten ≠ [])
    (h : ¬ ClaimsFailJointMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift θ
      (pcsMsgMulti msgs hs.sup hcap 0).claims) :
    ¬ ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims :=
  not_claimsFailJoint_of_not_claimsFailJointMulti M.toFieldModel sys.fri (v.shape M sys)
    (scheduleOfShape sys.fri (v.shape M sys)) (M.wellFormed sys.fri _ hs.sup.two)
    (scheduleValid_scheduleOfShape hcap hfl hs.sup.final) _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) h

omit [Inhabited D] [Field K] [DecidableEq K] [DecidableEq D] in
private theorem map_commitment_openingClaimsO {InputProof CommitProof : Type}
    (v : ShardView F EF D K) (proof : Proof F EF D InputProof CommitProof) (ζ : EF)
    (h1 : proof.stage1Commit = v.hdr.stage1Commit) (h2 : proof.stage2Commit = v.stage2)
    (h3 : proof.quotientCommit = v.quot) :
    (openingClaims sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaims ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

/-- **The round-`0` claims of a shard are the opening claims of a matching proof**: for a proof
with the shard's commitments, activation bits and heights, whose opened values at `rep M v.ζ` are
those the chain absorbed, `¬ ClaimsFailJoint` for the round-`0` message of the opening protocol
gives `¬ ClaimsFailJoint` for the opening claims of the proof. -/
theorem not_claimsFailJoint_openingClaims_of_pcsMsg {θ : ℝ} {InputProof CommitProof : Type}
    {v : ShardView F EF D K} (hs : SupportedJ M sys v)
    (proof : Proof F EF D InputProof CommitProof) (hact : proof.active = v.hdr.active)
    (hlog : proof.logDegrees = v.hdr.logDegrees) (hst1 : proof.stage1Commit = v.hdr.stage1Commit)
    (hst2 : proof.stage2Commit = v.stage2) (hq : proof.quotientCommit = v.quot)
    (hshape : shapeOk sys proof = true)
    (hvals : claimValues (openingClaims sys proof (rep M v.ζ)) = valuesOf msgs)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (h : ¬ ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims) :
    ¬ ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaims sys proof (rep M v.ζ)).map (·.commitment))
            (claimPoints (openingClaims sys proof (rep M v.ζ)))
            (claimValues (openingClaims sys proof (rep M v.ζ)))))
        (M.baseRows (comOf sys v msgs))) := by
  intro hcf
  have heq : starkShape sys M.extData.d proof.active proof.logDegrees = v.shape M sys := by
    unfold ShardView.shape; rw [hact, hlog]
  have key : ∀ (shape : ClaimShape)
      (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
      shape = v.shape M sys →
      ClaimsFailJoint (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
        (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
        ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
          (view M.toFieldModel sys.fri shape
            (firstMessage (v.commitments sys) (shapePoints (F := F) shape (rep M v.ζ))
              (valuesOf msgs)))
          (M.baseRows (comOf sys v msgs))) →
      ClaimsFailJoint hs.sup.params.ldt hs.sup.params.shift θ (pcsMsg msgs hs.sup 0).claims := by
    intro shape htwo h; subst h; exact id
  rw [map_commitment_openingClaimsO v proof _ hst1 hst2 hq,
    claimPoints_openingClaims sys proof hshape, ← M.degree_eq, hvals] at hcf
  exact h (key _ htwo heq hcf)

end Multi

end Cryptix.CertiFRI.Exec.Stark
