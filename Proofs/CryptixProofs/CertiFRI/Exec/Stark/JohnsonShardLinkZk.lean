import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBallZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardLink

/-!
# The shard-wide Johnson link for the hiding proof shape

Hiding counterpart of `claimsFailJoint_of_shardZFailJ` (`Exec/Stark/JohnsonShardLink.lean`): if
every shard-wide tuple of the hiding ball (`InShardBallZk`) fails the check at `ζ` of the hiding
check for some active circuit (`ShardZFailJZk`), while the proof passes `shapeOkZk`, the
constraint check of `System.hidingView` (which is `constraintsOkZk` for one active circuit) and
`zetaOk`, and `ζ` is off the cosets of the hiding shape, then the hiding opening claims fail
jointly (`ClaimsFailJoint`).

The joint decoder of `exists_jointDecoder_of_not_claimsFailJoint` decodes, from one agreement set
of the top subgroup, every committed column of every active circuit at its height `k + 1 + lb`
to a polynomial of degree at most `2 ^ (k + 1)`; these form one tuple of the shard-wide hiding
ball whose values at `ζ` and at its successor on the trace domain of `2 ^ k` points are the
opened values, which pass the executable check.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

private theorem isNone_eq_false_of_ne_noneSZk {α : Type} {o : Option α} (h : o ≠ none) :
    o.isNone = false := by
  cases o with
  | none => exact absurd rfl h
  | some _ => rfl

/-- **The shard-wide Johnson link for a hiding proof (`ShardZFailJZk → ClaimsFailJoint`).** -/
theorem claimsFailJoint_of_shardZFailJZk [Inhabited D] {InputProof CommitProof : Type}
    {θ : ℝ} {com : Compiled.Committed K D} (hfixed : sys.FixedOk)
    (proof : Proof F EF D InputProof CommitProof) (hshape : shapeOkZk prm sys proof = true)
    (β γ acc0 α ζ : EF)
    (hcheck : constraintsOk sys.hidingView proof β γ acc0 α ζ = true)
    (hzeta : zetaOk proof ζ = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (hidingShape sys M.extData.d prm proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hoff : OffCosetsZk M sys prm proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ShardZFailJZk M sys prm θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel acc0) (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α)
      (M.ext.toModel ζ)) :
    ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (firstMessage ((openingClaimsZk sys proof ζ).map (·.commitment))
            (claimPoints (openingClaimsZk sys proof ζ))
            (claimValues (openingClaimsZk sys proof ζ))))
        com) := by
  by_contra hnf
  set shape := hidingShape sys M.extData.d prm proof.active proof.logDegrees with hshape_def
  set lb := sys.fri.logBlowup
  set H := logMaxHeight lb shape
  have hsh : claimShape (openingClaimsZk sys proof ζ) = shape := by
    rw [claimShape_openingClaimsZk prm sys proof hshape ζ, ← M.degree_eq]
  have huni := widthsUniform_openingClaimsZk proof hshape ζ
  have hpoint : ∀ r ∈ claimRefs lb shape,
      M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0) ∉
        M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs lb (openingClaimsZk sys proof ζ) hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ shape.flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hm' := hoff _ hmem
    rw [hpt, hh]
    rcases point_of_mem_openingClaimsZk proof ζ hc hm hpo with h | h
    · rw [h]
      exact hm'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]
      exact hm'.2
  have hsz : (claimPoints (openingClaimsZk sys proof ζ)).size =
      (pointRefs lb shape).length := by
    rw [← hsh]; exact size_claimPointsZk _ _
  obtain ⟨A, Pf, hAsub, hAcard, hPf, hagree⟩ :=
    exists_jointDecoder_of_not_claimsFailJoint M (com := com) sys.fri shape htwo hθρ _ _ _
      hsz hfinal hpoint hnf
  have heval : ∀ r ∈ claimRefs lb (claimShape (openingClaimsZk sys proof ζ)),
      (Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
          (batchDims lb ((claimShape (openingClaimsZk sys proof ζ)).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints (openingClaimsZk sys proof ζ)).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues (openingClaimsZk sys proof ζ)).getD r.valueIdx 0) := by
    rw [hsh]; exact fun r hr => (hagree r hr).2
  -- The decoded shard tuple.
  let W₀ : ShardTuple sys proof.active (fun c => w12 c + qwOf M c.hidingView) K := fun i j =>
    let ci := (activeIndices proof.active)[i]
    let k := proof.logDegrees.getD i.val 0
    let gap := H - (k + 1 + lb)
    decodeOnSet ((A.image fun a => a ^ 2 ^ gap).image (M.shift * ·)) (2 ^ (k + 1))
      (circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
        proof.stage2Commit proof.quotientCommit (ci, i.val) j.val)
  have hPfk : ∀ (i : Fin (activeIndices proof.active).length) root dims mi col,
      Pf root dims mi col (proof.logDegrees.getD i.val 0 + 1 + lb) =
      decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + 1 + lb))).image (M.shift * ·))
        (2 ^ (proof.logDegrees.getD i.val 0 + 1))
        (M.colWord com root dims mi col (proof.logDegrees.getD i.val 0 + 1 + lb)) := by
    intro i root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  -- Every column of every active circuit is named by a claim at that circuit's height.
  have hcolClaim : ∀ (i : Fin (activeIndices proof.active).length)
      (j : Fin (w12 (sys.circuits.getD (activeIndices proof.active)[i] default) +
        qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView)),
      ∃ r ∈ claimRefs lb shape,
        r.logHeight = proof.logDegrees.getD i.val 0 + 1 + lb ∧
        circWordZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
            proof.stage2Commit proof.quotientCommit ((activeIndices proof.active)[i], i.val)
            j.val =
          M.colWord com (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
            (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight := by
    intro i ⟨j, hj⟩
    dsimp only
    set ci := (activeIndices proof.active)[i]
    set pos := i.val
    have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    obtain ⟨hci, hnoCommit⟩ := shapeOkZk_active hshape hp
    obtain ⟨-, -, -, -, hrows1, hrows2, hrowsQ, hrowsPre⟩ := active_of_shapeOkZk hshape hp
    obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :=
      openingClaimsZk_traces (sys := sys) proof ζ hp
    set c := sys.hidingView.circuits.getD ci default with hc_def
    have hch : c = (sys.circuits.getD ci default).hidingView := getD_circuits_hidingView hci
    have hpw : c.preprocessedWidth = (sys.circuits.getD ci default).preprocessedWidth := by
      rw [hch]; rfl
    have hmw : c.mainWidth = (sys.circuits.getD ci default).mainWidth := by rw [hch]; rfl
    have hsw : c.stage2Width = (sys.circuits.getD ci default).stage2Width := by rw [hch]; rfl
    have hw12 : w12 c = w12 (sys.circuits.getD ci default) := by rw [hch]; rfl
    have hqwc : qwOf M c = qwOf M (sys.circuits.getD ci default).hidingView := by rw [hch]
    have hrows1' : rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth = true := by
      rw [hmw]; exact hrows1
    have hrows2' : rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width = true := by
      rw [hsw]; exact hrows2
    have hrowsPre' : (sys.preprocessedIndices.getD ci none).isNone = false →
        rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth = true := by
      rw [hpw]; exact hrowsPre
    have hrowsQ' : rowsOk (proof.quotientOpened.getD pos #[]) 1
        (c.quotientDegree * M.extData.d) = true := by
      rw [hch, Circuit.quotientDegree_hidingView, M.degree_eq]; exact hrowsQ
    have hfixed' : (sys.preprocessedIndices.getD ci none) = none → c.preprocessedWidth = 0 := by
      intro hn
      rw [hpw]
      exact hfixed ci (by rw [hn]; rfl)
    have hj' : j < w12 c + qwOf M c := by rw [hw12, hqwc]; exact hj
    by_cases h1 : j < c.preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn
        have := hfixed' hn
        omega
      obtain ⟨root, hroot⟩ : ∃ root, sys.preprocessedCommit = some root := by
        cases hpc : sys.preprocessedCommit with
        | none => exact absurd (hnoCommit hpc) hsome
        | some root => exact ⟨root, rfl⟩
      obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed proof ζ hroot hp hci hsome
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb3
        hm3 (p := 0) (x := ζ) rfl (hrowsPre' (isNone_eq_false_of_ne_noneSZk hsome)) h1
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      rw [circWordZk_pre_eq M hroot h1, hcom, hrb, hrm, hrc, hrh]
    by_cases h2 : j < c.preprocessedWidth + c.mainWidth
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb0
        hm0 (p := 0) (x := ζ) (j := j - c.preprocessedWidth) rfl hrows1' (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : j = c.preprocessedWidth + (j - c.preprocessedWidth) := by omega
      rw [hi', circWordZk_main_eq M (show j - c.preprocessedWidth < c.mainWidth by omega), hcom,
        hrb, hrm, hrc, hrh]
    by_cases h3 : j < w12 c
    · have h3' : j < c.preprocessedWidth + c.mainWidth + c.stage2Width := h3
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb1
        hm1 (p := 0) (x := ζ) (j := j - c.preprocessedWidth - c.mainWidth) rfl hrows2'
        (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : j = c.preprocessedWidth + c.mainWidth +
          (j - c.preprocessedWidth - c.mainWidth) := by omega
      rw [hi', circWordZk_stage2_eq M
        (show j - c.preprocessedWidth - c.mainWidth < c.stage2Width by omega), hcom, hrb, hrm, hrc,
        hrh]
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col lb huni hb2
        hm2 (p := 0) (x := ζ) (j := j - w12 c) rfl hrowsQ'
        (by have : j < w12 c + qwOf M c := hj'; unfold qwOf at this; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : j = w12 c + (j - w12 c) := by omega
      rw [hi', circWordZk_quot_eq M, hcom, hrb, hrm, hrc, hrh]
  -- `W₀` lies in the shard-wide hiding ball witnessed by `A`.
  have hball : InShardBallZk M sys prm com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (fun c => w12 c + qwOf M c.hidingView) W₀ := by
    refine ⟨fun i j => degree_decodeOnSet_lt _ _ _, A, hAsub, hAcard, fun a ha i j => ?_⟩
    obtain ⟨r, hr, hrh, hword⟩ := hcolClaim i j
    have h1 := (hagree r hr).1 a ha
    have hPfr : Pf (((openingClaimsZk sys proof ζ).map (·.commitment)).getD r.batch default)
        (batchDims lb (shape.getD r.batch [])) r.matrix r.col r.logHeight = W₀ i j := by
      rw [hPf, hrh, Nat.add_sub_cancel]
      simpa only [W₀, hrh] using congrArg
        (decodeOnSet ((A.image fun a =>
          a ^ 2 ^ (H - (proof.logDegrees.getD i.val 0 + 1 + lb))).image (M.shift * ·))
          (2 ^ (proof.logDegrees.getD i.val 0 + 1))) hword.symm
    rw [hPfr, hrh] at h1
    rw [hrh] at hword
    dsimp only
    rw [congrFun hword _]
    exact h1
  -- Some active circuit fails the check at `ζ` on `W₀`.
  obtain ⟨i, hzi⟩ := hfail W₀ hball
  set ci := (activeIndices proof.active)[i]
  set pos := i.val
  have hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices proof.active) i
  have hpos : pos < (activeIndices proof.active).length := i.isLt
  obtain ⟨hci, hnoCommit⟩ := shapeOkZk_active hshape hp
  obtain ⟨-, -, -, -, hrows1, hrows2, hrowsQ, hrowsPre⟩ := active_of_shapeOkZk hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :=
    openingClaimsZk_traces (sys := sys) proof ζ hp
  set k := proof.logDegrees.getD pos 0
  set c := sys.hidingView.circuits.getD ci default with hc_def
  have hch : c = (sys.circuits.getD ci default).hidingView := getD_circuits_hidingView hci
  have hpw : c.preprocessedWidth = (sys.circuits.getD ci default).preprocessedWidth := by
    rw [hch]; rfl
  have hmw : c.mainWidth = (sys.circuits.getD ci default).mainWidth := by rw [hch]; rfl
  have hsw : c.stage2Width = (sys.circuits.getD ci default).stage2Width := by rw [hch]; rfl
  have hw12 : w12 c = w12 (sys.circuits.getD ci default) := by rw [hch]; rfl
  have hqwc : qwOf M c = qwOf M (sys.circuits.getD ci default).hidingView := by rw [hch]
  have hrows1' : rowsOk (proof.stage1Opened.getD pos #[]) 2 c.mainWidth = true := by
    rw [hmw]; exact hrows1
  have hrows2' : rowsOk (proof.stage2Opened.getD pos #[]) 2 c.stage2Width = true := by
    rw [hsw]; exact hrows2
  have hrowsPre' : (sys.preprocessedIndices.getD ci none).isNone = false →
      rowsOk (preprocessedRows sys proof ci) 2 c.preprocessedWidth = true := by
    rw [hpw]; exact hrowsPre
  have hrowsQ' : rowsOk (proof.quotientOpened.getD pos #[]) 1
      (c.quotientDegree * M.extData.d) = true := by
    rw [hch, Circuit.quotientDegree_hidingView, M.degree_eq]; exact hrowsQ
  have hfixed' : (sys.preprocessedIndices.getD ci none) = none → c.preprocessedWidth = 0 := by
    intro hn
    rw [hpw]
    exact hfixed ci (by rw [hn]; rfl)
  have hktwo : k + 1 + lb ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_memZk (prm := prm) (d := M.extData.d) hp).trans htwo
  have hprim := M.generator k (by omega)
  have hnext : M.ext.toModel (nextPoint (F := F) k ζ) = M.ext.toModel ζ * M.gen k := by
    rw [nextPoint, M.ext.map_mul, M.embed]
    rfl
  have hWlen : w12 c + qwOf M c =
      w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView := by
    rw [hw12, hqwc]
  have hmain : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.mainWidth) fun j =>
          ((colsOfTuple c (qwOf M c) (W₀ i)).main j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M lb Pf huni heval hb0 hm0 hx hrows1', hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.mainWidth := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_main _ _ _ hj (by show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; unfold w12; omega), hPfk i]
    dsimp only [W₀]
    rw [circWordZk_main_eq M hj]
  have hs2 : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage2Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.stage2Width) fun j =>
          ((colsOfTuple c (qwOf M c) (W₀ i)).stage2 j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M lb Pf huni heval hb1 hm1 hx hrows2', hsh]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.stage2Width := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_stage2 _ _ _ hj (by show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; unfold w12; omega), hPfk i]
    dsimp only [W₀]
    rw [circWordZk_stage2_eq M hj]
  have hpre : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.preprocessedWidth) fun j =>
          ((colsOfTuple c (qwOf M c) (W₀ i)).pre j.val).eval (M.ext.toModel x) := by
    intro p x hx
    by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : c.preprocessedWidth = 0 := hfixed' hnone
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, getD_map_mapZk, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none, Array.map_empty]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun i h₁ _ => absurd h₁ (Nat.not_lt_zero i)
    · rcases hroot : sys.preprocessedCommit with _ | root
      · exact absurd (hnoCommit hroot) hnone
      · obtain ⟨ms3, hb3, hm3⟩ := openingClaimsZk_fixed proof ζ hroot hp hci hnone
        rw [opened_rowWith M lb Pf huni heval hb3 hm3 hx
          (hrowsPre' (isNone_eq_false_of_ne_noneSZk hnone)), hsh]
        refine Array.ext (by simp) fun j h₁ _ => ?_
        have hj : j < c.preprocessedWidth := by simpa using h₁
        rw [Array.getElem_ofFn, Array.getElem_ofFn,
          colsOfTuple_pre _ _ _ hj (by show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; unfold w12; omega), hPfk i]
        dsimp only [W₀]
        rw [circWordZk_pre_eq M hroot hj]
  have hquot : ∀ j < c.quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD pos #[]).getD 0 #[]).map M.ext.toModel).getD j 0 =
        ((colsOfTuple c (qwOf M c) (W₀ i)).quotient j).eval (M.ext.toModel ζ) := by
    intro j hj
    have h := opened_rowWith M lb Pf huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := c.quotientDegree * M.extData.d) rfl hrowsQ'
    rw [getD_map_mapZk] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some,
      hsh, colsOfTuple_quotient _ _ _ (show j < qwOf M c from hj)
        (by have : j < qwOf M c := hj; show _ < w12 (sys.circuits.getD ci default) + qwOf M (sys.circuits.getD ci default).hidingView; rw [← hWlen]; omega), hPfk i]
    dsimp only [W₀]
    rw [circWordZk_quot_eq M]
  have hcirc := (circuitOk_iff M _ _ _ _ _ _ _ _ _ _ _ _).mp
    (List.all_eq_true.mp hcheck (ci, pos) hp)
  have key := (circuitCheck_iff_eval M.base.toModel M.extData c
    hprim.pow_eq_one (hprim.ne_zero (pow_ne_zero _ two_ne_zero)) _ _ _ _ _
    ((zetaOk_model M proof ζ hzeta).2 pos hpos)
    (colsOfTuple c (qwOf M c) (W₀ i))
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
  have hcols : colsOfTuple (sys.circuits.getD ci default).hidingView
      (qwOf M (sys.circuits.getD ci default).hidingView) (W₀ i) =
      colsOfTuple c (qwOf M c) (W₀ i) := by rw [hch]
  unfold CircZFail at hzi
  dsimp only at hzi
  rw [hpub, hcols] at hzi
  exact hzi key

end Cryptix.CertiFRI.Exec.Stark
