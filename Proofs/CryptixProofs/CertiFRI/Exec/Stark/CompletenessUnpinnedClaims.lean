import CryptixProofs.CertiFRI.Exec.Stark.HonestProverUnpinned
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard

/-!
# The opening claims of the honest proof without pinning

The opening claims of the honest proof without pinning are `openingClaims` of the proof skeleton
of the honest prover (`shardSkeleton`, `Exec/Stark/HonestProver.lean`): the main traces, the
lookup traces and the fixed traces of the active circuits at `ζ` and at its successor, the
quotients and the fixed traces of the inactive circuits at `ζ`. Their shape is `starkShape`
(`Exec/Stark/Shard.lean`).

This file proves that, with the committed data of the honest prover (`shardCommitted`), these
claims satisfy every hypothesis of the completeness of the opening prover (`PcsProver.complete`):
the statement is honest (`honestStatement_skeletonU`), it has the shape the opening proof
requires, every batch has a matrix, the committed rows have the widths of their matrices, the
widths of the claims are uniform, and the commitments of the claims are the commitments of the
input scheme to the committed matrices. Hence the opening check accepts the honest opening proof
(`pcsCheck_honestU`).

The shape `starkShape` differs from the pinned shape `starkShapePinned` only in the number of
points of the matrices (`forget_starkShapePinned`); the facts about the committed matrices, which
read only heights and widths, carry over from the pinned development.

## The checks

* `pcsShapeOkU`: the runnable check that the opening proof accepts the shape `starkShape` of a
  shard (as `pcsShapeOk`, on the unpinned shape);
* `ShardPointsGoodU`: the out-of-domain point `ζ` is not zero, lies outside every trace domain and,
  with its successor, outside the coset of every committed matrix of the shard.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-! ## The checks -/

section Checks

variable (sys : System F D)

/-- **The opening proof accepts the shape of the claims of a shard without pinning**: there is a
query, folding is allowed, every committed matrix is at least as tall as the final height, the
first domain exists in the field, and the shape is within the cap of the tensor batching
(`tensorCapOk`). -/
def pcsShapeOkU (d : ℕ) (w : ShardWitness F) : Bool :=
  let shape := starkShape sys d w.active w.logDegrees
  sys.fri.numQueries != 0 && sys.fri.maxLogArity != 0
    && shape.flatten.all (fun m => decide (sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup))
    && decide (logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    && tensorCapOk sys.fri shape

end Checks

section Points

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D)

/-- **The out-of-domain point of a shard is good**: `ζ` is not zero and lies outside the trace
domain of every active circuit, and `ζ` and its successor on the trace domain of the matrix lie
outside the coset of every committed matrix of the shard. -/
def ShardPointsGoodU (w : ShardWitness F) (ζ : K) : Prop :=
  ζ ≠ 0 ∧
    (∀ pos < (activeIndices w.active).length, ζ ^ 2 ^ w.logDegrees.getD pos 0 ≠ 1) ∧
    ∀ m ∈ (starkShape sys M.extData.d w.active w.logDegrees).flatten,
      ζ ∉ M.coset (m.logDegree + sys.fri.logBlowup) ∧
        ζ * M.gen m.logDegree ∉ M.coset (m.logDegree + sys.fri.logBlowup)

end Points

/-! ## The unpinned shape and the pinned shape -/

section Shape

variable {sys : System F D}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- **A matrix of `starkShape` has a matrix of the pinned shape at the same position**, of the
same height and width. -/
theorem exists_pinned_of_getElem? {d : ℕ} {active : Array Bool} {logDegrees : Array ℕ}
    {b mi : ℕ} {mats : List MatrixShape} {ms : MatrixShape}
    (hb : (starkShape sys d active logDegrees)[b]? = some mats) (hm : mats[mi]? = some ms) :
    ∃ mats' ms', (starkShapePinned sys d active logDegrees)[b]? = some mats' ∧
      mats'[mi]? = some ms' ∧ ms'.logDegree = ms.logDegree ∧ ms'.width = ms.width := by
  have h := congrArg (·[b]?) (forget_starkShapePinned sys d active logDegrees)
  simp only [List.getElem?_map, hb, Option.map_some] at h
  obtain ⟨mats', hmats', he⟩ := Option.map_eq_some_iff.mp h
  have h2 := congrArg (·[mi]?) he
  simp only [List.getElem?_map, hm, Option.map_some] at h2
  obtain ⟨ms', hms', he'⟩ := Option.map_eq_some_iff.mp h2
  simp only [shapeForget, Prod.mk.injEq] at he'
  exact ⟨mats', ms', hmats', hms', he'.1, he'.2⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- **Every batch of `starkShape` has a matrix**, for a witness that passes its shape check and a
key whose fixed commitment is present exactly when some circuit has a fixed trace. -/
theorem ne_nil_of_mem_starkShape
    (hcommit : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    {w : ShardWitness F} (hw : shardWitnessOk sys w = true) (d : ℕ) :
    ∀ mats ∈ starkShape sys d w.active w.logDegrees, mats ≠ [] := by
  intro mats hmats
  obtain ⟨b, hb⟩ := List.getElem?_of_mem hmats
  have h := congrArg (·[b]?) (forget_starkShapePinned sys d w.active w.logDegrees)
  simp only [List.getElem?_map, hb, Option.map_some] at h
  obtain ⟨mats', hmats', he⟩ := Option.map_eq_some_iff.mp h
  have hne := ne_nil_of_mem_starkShapePinned sys hcommit hw d mats' (List.mem_of_getElem? hmats')
  intro hnil
  rw [hnil, List.map_nil, List.map_eq_nil_iff] at he
  exact hne he

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- **Every matrix of `starkShape` is opened at some point.** -/
theorem numPoints_ne_of_mem_starkShape (active : Array Bool) (logDegrees : Array ℕ) (d : ℕ) :
    ∀ ms ∈ (starkShape sys d active logDegrees).flatten, ms.numPoints ≠ 0 := by
  intro ms hms
  obtain ⟨mats, hmats, hms⟩ := List.mem_flatten.mp hms
  have htr : ∀ (width : ℕ → ℕ) (np : ℕ), np ≠ 0 →
      ms ∈ traceShapes (activeIndices active) logDegrees width np → ms.numPoints ≠ 0 := by
    intro width np hnp h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact hnp
  simp only [starkShape, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmats
  rcases hmats with (rfl | rfl | rfl) | hmats
  · exact htr _ 2 (by omega) hms
  · exact htr _ 2 (by omega) hms
  · exact htr _ 1 (by omega) hms
  · cases hpc : sys.preprocessedCommit with
    | none => rw [hpc] at hmats; cases hmats
    | some c =>
      rw [hpc, List.mem_singleton] at hmats
      subst hmats
      obtain ⟨ci, -, hg⟩ := List.mem_filterMap.mp hms
      split at hg
      · cases hg
      · split at hg <;> (rw [Option.some.injEq] at hg; subst hg; simp)

omit [FieldOps F] [TwoAdicOps F] in
/-- The matrices of the batches of `starkShape`, with any rows, are those of the pinned shape:
they read only heights and widths. -/
theorem inputMatrices_starkShape (params : FriParams) (d : ℕ) (active : Array Bool)
    (logDegrees : Array ℕ) (w : Committed F K) :
    HonestProver.inputMatrices params (starkShape sys d active logDegrees) w =
      HonestProver.inputMatrices params (starkShapePinned sys d active logDegrees) w := by
  funext b
  have hl : ((starkShape sys d active logDegrees).getD b []).map shapeForget =
      ((starkShapePinned sys d active logDegrees).getD b []).map shapeForget := by
    have h := congrArg (·[b]?) (forget_starkShapePinned sys d active logDegrees)
    simp only [List.getElem?_map] at h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    cases h1 : (starkShapePinned sys d active logDegrees)[b]? <;>
      cases h2 : (starkShape sys d active logDegrees)[b]? <;>
      simp_all
  unfold HonestProver.inputMatrices
  generalize (starkShape sys d active logDegrees).getD b [] = l at hl
  generalize (starkShapePinned sys d active logDegrees).getD b [] = l' at hl
  refine List.ext_getElem? fun i => ?_
  have hi := congrArg (·[i]?) hl
  simp only [List.getElem?_map] at hi
  simp only [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  cases h1 : l[i]? <;> cases h2 : l'[i]? <;> simp only [h1, h2, Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq] at hi ⊢
  simp only [shapeForget, Prod.mk.injEq] at hi
  rw [hi.1, hi.2]

end Shape

/-! ## The committed data of the honest prover -/

section Committed

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

omit [DecidableEq K] in
/-- **The committed data of the honest prover, matrix by matrix of `starkShape`.** For every
matrix of the shape, every column has degree below the trace height, and every committed row has
the width of the matrix and holds, in the model, the values of the columns on the coset. -/
theorem shardCommitted_okU (hT : fixedTraceOk sys T = true) (w : ShardWitness F)
    (P : ShardPolys K) (hw : shardWitnessOk sys w = true) (βK γK acc αK : K)
    (hP : P.Honest M sys T w βK γK acc) {b mi : ℕ} {mats : List MatrixShape} {ms : MatrixShape}
    (hb : (starkShape sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
      w.logDegrees)[b]? = some mats)
    (hm : mats[mi]? = some ms) :
    (∀ col < ms.width, ((shardCommitted M sys T w P βK γK acc αK).poly b mi col).degree <
        ((2 ^ ms.logDegree : ℕ) : WithBot ℕ)) ∧
      ∀ i, ((shardCommitted M sys T w P βK γK acc αK).row b mi i).size = ms.width ∧
        ∀ col < ms.width,
          M.base.toModel (((shardCommitted M sys T w P βK γK acc αK).row b mi i).getD col 0) =
            ((shardCommitted M sys T w P βK γK acc αK).poly b mi col).eval
              (M.cosetPoint (ms.logDegree + sys.fri.logBlowup) i) := by
  obtain ⟨mats', ms', hb', hm', hlog, hwidth⟩ := exists_pinned_of_getElem? hb hm
  have h := shardCommitted_ok M sys T hT w P hw βK γK acc αK hP hb' hm'
  rw [hlog, hwidth] at h
  exact h

end Committed

/-! ## The claims -/

section Claims

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

omit [DecidableEq K] in
/-- **The claimed values of the honest proof without pinning are the values of its columns.** -/
theorem value_openingClaims_skeleton {IP CP : Type}
    (hrank : rankOk sys = true) (w : ShardWitness F) (P : ShardPolys K) (βK γK acc αK : K)
    (ζ : EF) (stage2 quot : D) (op : FriProof F EF D IP CP) {b mi : ℕ}
    {c : CommitmentOpening EF D} {m : MatrixOpening EF} {po : PointOpening EF}
    (hc : (openingClaims sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ)[b]? =
        some c)
    (hm : c.matrices[mi]? = some m) (hpo : po ∈ m.points) {j : ℕ} (hj : j < po.values.size) :
    M.ext.toModel (po.values.getD j 0) =
      ((shardCommitted M sys T w P βK γK acc αK).poly b mi j).eval (M.ext.toModel po.point) := by
  set ζK := M.ext.toModel ζ
  set prf := shardSkeleton M sys T commitIn w P βK γK acc αK ζK stage2 quot op
  have hgood2 : ∀ (cols : ℕ → K[X]) (width k : ℕ) (i : ℕ) (pt : EF) (row : Array EF),
      [ζ, nextPoint (F := F) k ζ][i]? = some pt →
      #[openRow M width cols ζK, openRow M width cols (ζK * M.gen k)][i]? = some row →
      RowGood M cols (M.ext.toModel pt) row := by
    intro cols width k i pt row hpt hrow
    match i, hpt, hrow with
    | 0, hpt, hrow =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hpt
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst hpt hrow
      exact rowGood_openRow M _ _ _
    | 1, hpt, hrow =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpt
      simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hrow
      subst hpt hrow
      rw [toModel_nextPoint]
      exact rowGood_openRow M _ _ _
    | i + 2, hpt, _ => simp at hpt
  have hgood1 : ∀ (cols : ℕ → K[X]) (width : ℕ) (i : ℕ) (pt : EF) (row : Array EF),
      [ζ][i]? = some pt → #[openRow M width cols ζK][i]? = some row →
      RowGood M cols (M.ext.toModel pt) row := by
    intro cols width i pt row hpt hrow
    match i, hpt, hrow with
    | 0, hpt, hrow =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hpt
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst hpt hrow
      exact rowGood_openRow M _ _ _
    | i + 1, hpt, _ => simp at hpt
  have htraces : ∀ (f : ℕ × ℕ → MatrixOpening EF) (cols : ℕ → ℕ → K[X]),
      (∀ p ∈ (activeIndices w.active).zipIdx, ∀ po ∈ (f p).points, ∀ j < po.values.size,
        M.ext.toModel (po.values.getD j 0) = (cols p.2 j).eval (M.ext.toModel po.point)) →
      ((activeIndices w.active).zipIdx.map f).toArray[mi]? = some m →
      M.ext.toModel (po.values.getD j 0) = (cols mi j).eval (M.ext.toModel po.point) := by
    intro f cols hf hmi
    rw [List.getElem?_toArray] at hmi
    obtain ⟨ci, hp, rfl⟩ := exists_of_getElem?_map_zipIdx hmi
    exact hf _ hp po hpo j hj
  have hstage1 : ∀ p ∈ (activeIndices w.active).zipIdx,
      prf.stage1Opened.getD p.2 #[] =
        #[openRow M (sys.circuits.getD p.1 default).mainWidth (P.main p.2) ζK,
          openRow M (sys.circuits.getD p.1 default).mainWidth (P.main p.2)
            (ζK * M.gen (w.logDegrees.getD p.2 0))] := by
    rintro ⟨ci, pos⟩ hp
    exact getD_map_zipIdx_toArray _ hp _
  have hstage2 : ∀ p ∈ (activeIndices w.active).zipIdx,
      prf.stage2Opened.getD p.2 #[] =
        #[openRow M (sys.circuits.getD p.1 default).stage2Width (P.stage2 βK γK acc p.2) ζK,
          openRow M (sys.circuits.getD p.1 default).stage2Width (P.stage2 βK γK acc p.2)
            (ζK * M.gen (w.logDegrees.getD p.2 0))] := by
    rintro ⟨ci, pos⟩ hp
    exact getD_map_zipIdx_toArray _ hp _
  have hquot : ∀ p ∈ (activeIndices w.active).zipIdx,
      prf.quotientOpened.getD p.2 #[] =
        #[openRow M ((sys.circuits.getD p.1 default).quotientDegree *
          ExtensionOps.degree (F := F) (EF := EF)) (P.quotient βK γK acc αK p.2) ζK] := by
    rintro ⟨ci, pos⟩ hp
    exact getD_map_zipIdx_toArray _ hp _
  simp only [openingClaims] at hc
  match b, hc with
  | 0, hc =>
    rw [Array.getElem?_append_left (by simp)] at hc
    simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    refine htraces _ P.main (fun p hp po hpo j hj => ?_) hm
    refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
    rw [hstage1 p hp] at hrow
    exact hgood2 _ _ _ i pt row hpt hrow
  | 1, hc =>
    rw [Array.getElem?_append_left (by simp)] at hc
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hc
    subst hc
    refine htraces _ (P.stage2 βK γK acc) (fun p hp po hpo j hj => ?_) hm
    refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
    rw [hstage2 p hp] at hrow
    exact hgood2 _ _ _ i pt row hpt hrow
  | 2, hc =>
    rw [Array.getElem?_append_left (by simp)] at hc
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hc
    subst hc
    refine htraces _ (P.quotient βK γK acc αK) (fun p hp po hpo j hj => ?_) hm
    refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
    rw [hquot p hp] at hrow
    exact hgood1 _ _ i pt row hpt hrow
  | b + 3, hc =>
    rw [Array.getElem?_append_right (by simp)] at hc
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hc
    cases hpc : sys.preprocessedCommit with
    | none => rw [hpc] at hc; simp at hc
    | some root =>
      rw [hpc] at hc
      cases b with
      | succ b => simp at hc
      | zero =>
        simp only [Nat.zero_add, Nat.sub_self, List.getElem?_toArray, List.getElem?_cons_zero,
          Option.some.injEq] at hc
        subst hc
        rw [List.getElem?_toArray] at hm
        obtain ⟨ci, hci, hg⟩ := exists_of_getElem?_filterMap _
          (fun c => (sys.preprocessedIndices.getD c none).isSome)
          (fun c => by
            cases sys.preprocessedIndices.getD c none with
            | none => simp
            | some v =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
              split <;> rfl) _ hm
        replace hci : (fixedCircuits sys)[mi]? = some ci := hci
        have hmem := (mem_fixedCircuits sys).mp (List.mem_of_getElem? hci)
        have hn : (sys.preprocessedIndices.getD ci none).isNone = false := by
          have := hmem.2
          revert this
          cases sys.preprocessedIndices.getD ci none <;> simp
        have hpoly : ∀ col, (shardCommitted M sys T w P βK γK acc αK).poly (0 + 3) mi col =
            fixedCol M sys T ci col := by
          intro col
          show fixedCol M sys T ((fixedCircuits sys).getD mi 0) col = _
          rw [List.getD_eq_getElem?_getD, hci, Option.getD_some]
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at hg
        rw [hpoly]
        cases hidx : (activeIndices prf.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hg
          subst hg
          refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
          have hp : (ci, pos) ∈ (activeIndices w.active).zipIdx := mem_zipIdx_of_idxOf? hidx
          rw [preprocessedRows_skeleton_active M sys T commitIn w P βK γK acc αK ζK stage2 quot
            op hrank hmem.1 hmem.2 hp] at hrow
          exact hgood2 _ _ _ i pt row hpt hrow
        | none =>
          rw [hidx, Option.some.injEq] at hg
          subst hg
          refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
          rw [preprocessedRows_skeleton_inactive M sys T commitIn w P βK γK acc αK ζK stage2
            quot op hrank hmem.1 hmem.2 (List.idxOf?_eq_none_iff.mp hidx)] at hrow
          exact hgood1 _ _ i pt row hpt hrow

variable {IP CP : Type} (hfixed : sys.FixedOk) (hrank : rankOk sys = true)
  (hT : fixedTraceOk sys T = true)
  (hcommit : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
  (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
  (βK γK acc αK : K) (ζ : EF) (stage2 quot : D) (op : FriProof F EF D IP CP)

omit [DecidableEq K] in
include hrank hT hcommit hw in
/-- The opening claims of the honest proof without pinning have the shape `starkShape`. -/
theorem claimShape_skeletonU :
    claimShape (openingClaims sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ) =
      starkShape sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees :=
  claimShape_openingClaims sys _
    (shapeOk_skeleton M sys T commitIn hrank hT hcommit w P hw _ _ _ _ _ _ _ _) ζ

omit [DecidableEq K] in
include hrank hT hcommit hw in
/-- The opening claims of the honest proof without pinning have uniform widths. -/
theorem widthsUniform_skeletonU :
    widthsUniform (openingClaims sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ) =
      true :=
  widthsUniform_openingClaims sys _
    (shapeOk_skeleton M sys T commitIn hrank hT hcommit w P hw _ _ _ _ _ _ _ _) ζ

include hrank hT hcommit hw in
/-- **The opening claims of the honest proof without pinning are honest** for the committed data
of the honest prover, when its polynomials are honest and the out-of-domain point is good. -/
theorem honestStatement_skeletonU (hP : P.Honest M sys T w βK γK acc)
    (hgood : ShardPointsGoodU M sys w (M.ext.toModel ζ))
    (hlog : logMaxHeight sys.fri.logBlowup (claimShape (openingClaims sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ)) ≤
        TwoAdicOps.twoAdicity (F := F)) :
    HonestStatement M.toFieldModel sys.fri (claimShape (openingClaims sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ))
      (M.wellFormed sys.fri _ hlog) (shardCommitted M sys T w P βK γK acc αK)
      (claimPoints (openingClaims sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ))
      (claimValues (openingClaims sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ)) := by
  set claims := openingClaims sys
    (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ
    with hclaims
  have hS := claimShape_skeletonU M sys T commitIn hrank hT hcommit w P hw βK γK acc αK ζ
    stage2 quot op
  have huni := widthsUniform_skeletonU M sys T commitIn hrank hT hcommit w P hw βK γK acc
    αK ζ stage2 quot op
  rw [← hclaims] at hS huni
  set lb := sys.fri.logBlowup
  have hmat : ∀ {c : ClaimRef}, c ∈ claimRefs lb (claimShape claims) →
      ∃ mats ms, (starkShape sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
          w.logDegrees)[c.batch]? = some mats ∧ mats[c.matrix]? = some ms ∧
        c.logHeight = ms.logDegree + lb ∧ c.col < ms.width ∧
        ms ∈ (claimShape claims).flatten := by
    intro c hc
    obtain ⟨p, hp, hb, hmi, hh, hcol⟩ := mem_claimRefs hc
    obtain ⟨mats, ms, hmats, hms, hph, hpw⟩ := mem_pointRefs (List.mem_of_getElem? hp)
    refine ⟨mats, ms, by rw [← hS, hb]; exact hmats, by rw [hmi]; exact hms, by rw [hh, hph],
      by rw [← hpw]; exact hcol, ?_⟩
    exact List.mem_flatten.mpr ⟨mats, List.mem_of_getElem? hmats, List.mem_of_getElem? hms⟩
  refine ⟨fun c hc => ?_, fun c hc i _ => ?_, fun c hc => ?_, fun p pointIdx hp i => ?_⟩
  · obtain ⟨mats, ms, hmats, hms, hh, hcol, -⟩ := hmat hc
    rw [hh, Nat.add_sub_cancel]
    exact (shardCommitted_okU M sys T hT w P hw βK γK acc αK hP hmats hms).1 _ hcol
  · obtain ⟨mats, ms, hmats, hms, hh, hcol, hmem⟩ := hmat hc
    have hle : c.logHeight ≤ logMaxHeight lb (claimShape claims) := by
      rw [hh]; exact le_logMaxHeight hmem
    change M.base.toModel _ = Polynomial.eval
      (M.shift * pointOfIndex (M.gen (logMaxHeight lb (claimShape claims)))
        (logMaxHeight lb (claimShape claims)) c.logHeight i) _
    rw [shift_pointOfIndex M hlog hle, hh]
    exact ((shardCommitted_okU M sys T hT w P hw βK γK acc αK hP hmats hms).2 i).2 _ hcol
  · obtain ⟨c', m, po, hb, hm, hpo, -, hcol, hpt, hval⟩ :=
      exists_opening_of_mem_claimRefs lb claims huni hc 0
    rw [hval, hpt]
    exact value_openingClaims_skeleton M sys T commitIn hrank w P βK γK acc αK ζ
      stage2 quot op hb hm hpo hcol
  · obtain ⟨c', m, po, hb, hm, hpo, hlh, hpt⟩ :=
      exists_opening_of_getElem?_pointRefs lb claims hp 0
    obtain ⟨mats, ms, hmats, hms, hph, -⟩ := mem_pointRefs (List.mem_of_getElem? hp)
    have hle : p.logHeight ≤ logMaxHeight lb (claimShape claims) := by
      rw [hph]
      exact le_logMaxHeight
        (List.mem_flatten.mpr ⟨mats, List.mem_of_getElem? hmats, List.mem_of_getElem? hms⟩)
    change M.ext.toModel _ ≠ M.shift * pointOfIndex (M.gen (logMaxHeight lb (claimShape claims)))
      (logMaxHeight lb (claimShape claims)) p.logHeight i
    rw [shift_pointOfIndex M hlog hle, hpt]
    have hcm := mem_flatten_claimShape (Array.mem_of_getElem? hb) (Array.mem_of_getElem? hm)
    rw [hS, ← M.degree_eq] at hcm
    obtain ⟨hζ, hnext⟩ := hgood.2.2 _ hcm
    intro heq
    have hin : M.ext.toModel po.point ∈ M.coset (m.logDegree + lb) := by
      rw [heq, ← hlh]; exact cosetPoint_mem_coset M _ _
    rcases point_of_mem_openingClaims sys _ ζ (Array.mem_of_getElem? hb)
        (Array.mem_of_getElem? hm) hpo with h | h
    · rw [h] at hin; exact hζ hin
    · rw [h, toModel_nextPoint] at hin; exact hnext hin

end Claims

/-! ## The opening check -/

section Pcs

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

/-- **The opening check accepts the opening proof of the honest prover** on the opening claims
of the honest proof without pinning, from any challenger state `st`. -/
theorem pcsCheck_honestU [Inhabited D] {IP CP : Type}
    (check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool)
    (prover : PcsProver M commitIn check)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (βK γK acc αK : K) (ζ : EF) (st : σ)
    (hP : P.Honest M sys T w βK γK acc)
    (hgood : ShardPointsGoodU M sys w (M.ext.toModel ζ))
    (hpre : prover.pre st sys.fri (shardCommitted M sys T w P βK γK acc αK)
      (openingClaims sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
          (commitIn (stage2Mats M sys w P βK γK acc))
          (commitIn (quotientMats M sys w P βK γK acc αK)) emptyFriProof) ζ)) :
    check st sys.fri
      (openingClaims sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
          (commitIn (stage2Mats M sys w P βK γK acc))
          (commitIn (quotientMats M sys w P βK γK acc αK)) emptyFriProof) ζ)
      (prover.prove st sys.fri (shardCommitted M sys T w P βK γK acc αK)
        (openingClaims sys
          (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
            (commitIn (stage2Mats M sys w P βK γK acc))
            (commitIn (quotientMats M sys w P βK γK acc αK)) emptyFriProof) ζ)) = true := by
  have hiff := isNone_iff_of_commit M sys T commitIn hcommit
  set stage2 := commitIn (stage2Mats M sys w P βK γK acc)
  set quot := commitIn (quotientMats M sys w P βK γK acc αK)
  set claims := openingClaims sys
    (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot
      (emptyFriProof (F := F) (EF := EF) (D := D))) ζ
    with hclaims
  have hS := claimShape_skeletonU M sys T commitIn hrank hT hiff w P hw βK γK acc αK ζ
    stage2 quot (emptyFriProof (F := F) (EF := EF) (D := D))
  have huni := widthsUniform_skeletonU M sys T commitIn hrank hT hiff w P hw βK γK acc αK ζ
    stage2 quot (emptyFriProof (F := F) (EF := EF) (D := D))
  rw [← hclaims] at hS huni
  simp only [pcsShapeOkU, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hpcs
  obtain ⟨⟨⟨⟨hq, ha⟩, hfin⟩, hle⟩, -⟩ := hpcs
  have hlog : logMaxHeight sys.fri.logBlowup (claimShape claims) ≤
      TwoAdicOps.twoAdicity (F := F) := by rw [hS]; exact hle
  have hne := ne_nil_of_mem_starkShape hiff hw (ExtensionOps.degree (F := F) (EF := EF))
  refine prover.complete st sys.fri _ claims hlog
    (honestStatement_skeletonU M sys T commitIn hrank hT hiff w P hw βK γK acc αK ζ
      stage2 quot _ hP hgood hlog) ?_ ?_ ?_ huni ?_ hpre
  · refine ⟨hq, ha, ?_, ?_, ?_, hlog, size_claimPoints _ _,
      size_claimValues_of_uniform _ _ huni⟩
    · rw [hS]
      intro h
      have hmem : traceShapes (activeIndices w.active) w.logDegrees
          (fun ci => (sys.circuits.getD ci default).mainWidth) 2 ∈
          starkShape sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees := by
        simp [starkShape]
      exact hne _ hmem (List.flatten_eq_nil_iff.mp h _ hmem)
    · rw [hS]
      exact numPoints_ne_of_mem_starkShape _ _ _
    · rw [hS]
      exact hfin
  · rw [hS]
    exact hne
  · intro b mi mats ms hb hm i _
    rw [hS] at hb
    exact ((shardCommitted_okU M sys T hT w P hw βK γK acc αK hP hb hm).2 i).1
  · rw [hS, inputMatrices_starkShape]
    have htr : ∀ (width : ℕ → ℕ) (np : ℕ) (cols : ℕ → ℕ → K[X]) (b : ℕ),
        (∀ p ∈ (activeIndices w.active).zipIdx,
          (shardCommitted M sys T w P βK γK acc αK).row b p.2 =
            (ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD p.2 0) (width p.1) (cols p.2)).row) →
        (traceShapes (activeIndices w.active) w.logDegrees width np).zipIdx.map (fun x =>
          ({ logHeight := x.1.logDegree + sys.fri.logBlowup, width := x.1.width,
             row := (shardCommitted M sys T w P βK γK acc αK).row b x.2 } : Merkle.Matrix F)) =
          (activeIndices w.active).zipIdx.map fun p =>
            ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD p.2 0) (width p.1) (cols p.2) :=
      fun width np cols b h => inputMatrices_traces M sys.fri.logBlowup _ _ width np cols _ h
    have hrow : ∀ (l : List (Merkle.Matrix F)) (f : ℕ × ℕ → Merkle.Matrix F),
        l = (activeIndices w.active).zipIdx.map f →
        ∀ p ∈ (activeIndices w.active).zipIdx,
          (l.getD p.2 ⟨0, 0, fun _ => #[]⟩).row = (f p).row := by
      rintro l f rfl ⟨ci, pos⟩ hp
      rw [getD_map_zipIdx f hp]
    have h0 : HonestProver.inputMatrices sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
        (shardCommitted M sys T w P βK γK acc αK) 0 = stage1Mats M sys w P :=
      htr (fun ci => (sys.circuits.getD ci default).mainWidth) 3 P.main 0 (hrow _ _ rfl)
    have h1 : HonestProver.inputMatrices sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
        (shardCommitted M sys T w P βK γK acc αK) 1 = stage2Mats M sys w P βK γK acc :=
      htr (fun ci => (sys.circuits.getD ci default).stage2Width) 2 (P.stage2 βK γK acc) 1
        (hrow _ _ rfl)
    have h2 : HonestProver.inputMatrices sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
        (shardCommitted M sys T w P βK γK acc αK) 2 = quotientMats M sys w P βK γK acc αK :=
      htr (fun ci => (sys.circuits.getD ci default).quotientDegree *
        ExtensionOps.degree (F := F) (EF := EF)) 1 (P.quotient βK γK acc αK) 2 (hrow _ _ rfl)
    cases hpc : sys.preprocessedCommit with
    | none =>
      have hlen : (starkShape sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
          w.logDegrees).length = 3 := by simp [starkShape, hpc]
      rw [← Array.toList_inj, Array.toList_ofFn, hlen]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, h0, h1,
        h2]
      simp [claims, openingClaims, hpc, shardSkeleton, stage2, quot]
    | some c =>
      have hc : c = commitIn (fixedMatsF M sys T) := by
        rw [hcommit] at hpc
        split at hpc
        · cases hpc
        · exact (Option.some.inj hpc).symm
      have h3 : HonestProver.inputMatrices sys.fri
          (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active w.logDegrees)
          (shardCommitted M sys T w P βK γK acc αK) 3 = fixedMatsF M sys T := by
        rw [← inputMatrices_fixed M sys T hT w P hw βK γK acc αK]
        simp [HonestProver.inputMatrices, starkShapePinned, hpc]
      have hlen : (starkShape sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
          w.logDegrees).length = 4 := by simp [starkShape, hpc]
      rw [← Array.toList_inj, Array.toList_ofFn, hlen]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, h0, h1,
        h2]
      simp [claims, openingClaims, hpc, shardSkeleton, stage2, quot, hc, h3]

end Pcs

end Cryptix.CertiFRI.Exec.Stark
