import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Basic

/-!
# The committed data of the honest prover

For every matrix of the pinned shape of a shard (`starkShapePinned`), the polynomials behind the
commitments of the honest prover (`shardCommitted`) have degree below the trace height, and the
committed rows have the width of the matrix and hold, in the model, the values of the
polynomials on the coset of the matrix (`shardCommitted_ok`). The matrices of every batch are
those the prover commits to (`inputMatrices_shardCommitted`), and no batch is empty
(`ne_nil_of_mem_starkShapePinned`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Lists -/

section Lists

/-- An entry of a list mapped over its indexed elements. -/
theorem exists_of_getElem?_map_zipIdx {α β : Type} {f : α × ℕ → β} {l : List α} {i : ℕ}
    {y : β} (h : (l.zipIdx.map f)[i]? = some y) : ∃ a, (a, i) ∈ l.zipIdx ∧ y = f (a, i) := by
  rw [List.getElem?_map, List.getElem?_zipIdx] at h
  cases ha : l[i]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha, Option.map_some, Nat.zero_add, Option.some.injEq] at h
    exact ⟨a, List.mem_zipIdx_iff_getElem?.mpr ha, h.symm⟩

/-- An entry of the values of a partial function on a list is the value at the entry of the same
position among the elements with a value. -/
theorem exists_of_getElem?_filterMap {α β : Type} (g : α → Option β) (q : α → Bool)
    (hq : ∀ a, (g a).isSome = q a) :
    ∀ (l : List α) {i : ℕ} {y : β}, (l.filterMap g)[i]? = some y →
      ∃ a, (l.filter q)[i]? = some a ∧ g a = some y := by
  intro l
  induction l with
  | nil => intro i y h; simp at h
  | cons a l ih =>
    intro i y h
    cases hga : g a with
    | none =>
      have hqa : q a = false := by rw [← hq, hga]; rfl
      rw [List.filterMap_cons_none hga] at h
      rw [List.filter_cons_of_neg (by simp [hqa])]
      exact ih h
    | some b =>
      have hqa : q a = true := by rw [← hq, hga]; rfl
      rw [List.filterMap_cons_some hga] at h
      rw [List.filter_cons_of_pos hqa]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨a, rfl, by rw [hga, h]⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        simpa using ih h

/-- A partial function with a value exactly on the elements passing a test has as many values as
there are such elements. -/
theorem length_filterMap_eq {α β : Type} (g : α → Option β) (q : α → Bool)
    (hq : ∀ a, (g a).isSome = q a) (l : List α) :
    (l.filterMap g).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hga : g a with
    | none =>
      have hqa : q a = false := by rw [← hq, hga]; rfl
      rw [List.filterMap_cons_none hga, List.filter_cons_of_neg (by simp [hqa]), ih]
    | some b =>
      have hqa : q a = true := by rw [← hq, hga]; rfl
      rw [List.filterMap_cons_some hga, List.filter_cons_of_pos hqa, List.length_cons,
        List.length_cons, ih]

end Lists

/-! ## The heights of the fixed traces -/

section Heights

variable {F D : Type} [FieldOps F] [TwoAdicOps F] {sys : System F D} {T : FixedTrace F}

/-- The log height of a fixed trace that passes the shape check is the log of the height the
system fixes. -/
theorem fixedLog_eq (hT : fixedTraceOk sys T = true) {ci : ℕ}
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true) :
    fixedLog T ci = Nat.log2 (sys.circuits.getD ci default).preprocessedHeight := by
  rw [fixedLog, (fixedTraceOk_spec hT hfix).2.2.2]

/-- The log trace height of an active circuit with a fixed trace is that of its fixed trace. -/
theorem logDegree_eq_fixedLog (hT : fixedTraceOk sys T = true) {w : ShardWitness F}
    (hw : shardWitnessOk sys w = true) {ci pos : ℕ}
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true)
    (hp : (ci, pos) ∈ (activeIndices w.active).zipIdx) :
    w.logDegrees.getD pos 0 = fixedLog T ci := by
  rw [fixedLog_eq hT hfix]
  have hph := (fixedTraceOk_spec hT hfix).2.1
  rcases ((shardWitnessOk_spec sys hw).2.2.2 _ hp).2.2 with h0 | h2
  · rw [h0] at hph
    simp at hph
  · rw [← h2, Nat.log2_two_pow]

/-- The log height of a fixed trace that passes the shape check exists in the field. -/
theorem fixedLog_le (hT : fixedTraceOk sys T = true) {ci : ℕ}
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true) :
    fixedLog T ci + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
  rw [fixedLog_eq hT hfix]
  exact (fixedTraceOk_spec hT hfix).2.2.1

/-- **The shape of the fixed trace at position `mi`** of the pinned shape: the fixed trace of the
circuit at position `mi` of `fixedCircuits`, with its log height and its width. -/
theorem getElem?_fixedShapesPinned (hT : fixedTraceOk sys T = true) {w : ShardWitness F}
    (hw : shardWitnessOk sys w = true) {mi : ℕ} {ms : MatrixShape}
    (h : (fixedShapesPinned sys (activeIndices w.active) w.logDegrees)[mi]? = some ms) :
    ∃ ci, (fixedCircuits sys)[mi]? = some ci ∧ ms.logDegree = fixedLog T ci ∧
      ms.width = (sys.circuits.getD ci default).preprocessedWidth := by
  obtain ⟨ci, hci, hg⟩ := exists_of_getElem?_filterMap _
    (fun c => (sys.preprocessedIndices.getD c none).isSome)
    (fun c => by
      cases sys.preprocessedIndices.getD c none with
      | none => simp
      | some v =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
        split <;> rfl) _ h
  have hfix : (sys.preprocessedIndices.getD ci none).isSome = true :=
    ((mem_fixedCircuits sys).mp (List.mem_of_getElem? hci)).2
  have hn : (sys.preprocessedIndices.getD ci none).isNone = false := by
    revert hfix
    cases sys.preprocessedIndices.getD ci none <;> simp
  refine ⟨ci, hci, ?_⟩
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at hg
  cases hidx : (activeIndices w.active).idxOf? ci with
  | some pos =>
    rw [hidx, Option.some.injEq] at hg
    subst hg
    exact ⟨logDegree_eq_fixedLog hT hw hfix (mem_zipIdx_of_idxOf? hidx), rfl⟩
  | none =>
    rw [hidx, Option.some.injEq] at hg
    subst hg
    exact ⟨(fixedLog_eq hT hfix).symm, rfl⟩

omit [FieldOps F] [TwoAdicOps F] in
/-- The pinned shape has one fixed trace per circuit with one. -/
theorem length_fixedShapesPinned (act : List ℕ) (logDegrees : Array ℕ) :
    (fixedShapesPinned sys act logDegrees).length = (fixedCircuits sys).length := by
  refine length_filterMap_eq _ (fun c => (sys.preprocessedIndices.getD c none).isSome)
    (fun c => ?_) _
  cases sys.preprocessedIndices.getD c none with
  | none => simp
  | some v =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
    split <;> rfl

end Heights

/-! ## The low-degree extensions -/

section Lde

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (M : StarkModel F EF K)

/-- The points of a coset are base-field values. -/
theorem cosetPoint_mem_baseField (h i : ℕ) : M.cosetPoint h i ∈ baseField M :=
  (baseField M).mul_mem ⟨_, rfl⟩ ((baseField M).pow_mem ⟨_, rfl⟩ _)

/-- `baseOf` inverts the base field on its values. -/
theorem toModel_baseOf {x : K} (hx : x ∈ baseField M) : M.base.toModel (baseOf M x) = x :=
  @Function.invFun_eq F K ⟨0⟩ M.base.toModel x hx

/-- **The low-degree extension of columns of base-field values.** Its rows have its width and
hold, in the model, the values of the columns on the coset. -/
theorem ldeMatrix_row (lb k width : ℕ) (cols : ℕ → K[X])
    (hmem : ∀ col, ∀ x ∈ baseField M, (cols col).eval x ∈ baseField M) (i : ℕ) :
    ((ldeMatrix M lb k width cols).row i).size = width ∧ ∀ col < width,
      M.base.toModel (((ldeMatrix M lb k width cols).row i).getD col 0) =
        (cols col).eval (M.cosetPoint (k + lb) i) := by
  refine ⟨by simp [ldeMatrix], fun col hcol => ?_⟩
  simp only [ldeMatrix]
  rw [getD_ofFn _ hcol]
  exact toModel_baseOf M (hmem col _ (cosetPoint_mem_baseField M _ _))

/-- A polynomial of natural degree below `n` has degree below `n`. -/
theorem degree_lt_of_natDegree_lt {p : K[X]} {n : ℕ} (h : p.natDegree < n) :
    p.degree < (n : WithBot ℕ) :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

end Lde

/-! ## The committed data -/

section Committed

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

omit [DecidableEq K] in
/-- The matrix of the fixed trace of the circuit at position `mi` of `fixedCircuits`, over the
base field. -/
theorem getElem?_fixedMatsF {mi ci : ℕ}
    (hci : (fixedCircuits sys)[mi]? = some ci) :
    (fixedMatsF M sys T)[mi]? = some (matrixMap (baseOf M)
      (fixedMatrix M sys.fri.logBlowup T ci (sys.circuits.getD ci default).preprocessedWidth)) := by
  have hmem := (mem_fixedCircuits sys).mp (List.mem_of_getElem? hci)
  have hrank : fixedRank sys ci = mi := by
    have h1 := getElem?_fixedCircuits_fixedRank sys hmem.1 hmem.2
    have hnd : (fixedCircuits sys).Nodup := List.Nodup.filter _ List.nodup_range
    obtain ⟨h1l, h1e⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨hml, hme⟩ := List.getElem?_eq_some_iff.mp hci
    exact (hnd.getElem_inj_iff (hi := h1l) (hj := hml)).mp (h1e.trans hme.symm)
  rw [fixedMatsF, List.getElem?_map, ← hrank, getElem?_fixedMats hmem.1 hmem.2, Option.map_some]

omit [DecidableEq K] in
/-- **The committed data of the honest prover, matrix by matrix.** For every matrix of the
pinned shape, every column has degree below the trace height, and every committed row has the
width of the matrix and holds, in the model, the values of the columns on the coset. -/
theorem shardCommitted_ok (hT : fixedTraceOk sys T = true) (w : ShardWitness F)
    (P : ShardPolys K) (hw : shardWitnessOk sys w = true) (βK γK acc αK : K)
    (hP : P.Honest M sys T w βK γK acc) {b mi : ℕ} {mats : List MatrixShape} {ms : MatrixShape}
    (hb : (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) w.active
      w.logDegrees)[b]? = some mats)
    (hm : mats[mi]? = some ms) :
    (∀ col < ms.width, ((shardCommitted M sys T w P βK γK acc αK).poly b mi col).degree <
        ((2 ^ ms.logDegree : ℕ) : WithBot ℕ)) ∧
      ∀ i, ((shardCommitted M sys T w P βK γK acc αK).row b mi i).size = ms.width ∧
        ∀ col < ms.width,
          M.base.toModel (((shardCommitted M sys T w P βK γK acc αK).row b mi i).getD col 0) =
            ((shardCommitted M sys T w P βK γK acc αK).poly b mi col).eval
              (M.cosetPoint (ms.logDegree + sys.fri.logBlowup) i) := by
  have hdflt : ∀ {l : List (Merkle.Matrix F)} {mi : ℕ} {m : Merkle.Matrix F},
      l[mi]? = some m → (l.getD mi ⟨0, 0, fun _ => #[]⟩).row = m.row := by
    intro l mi m h
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
  -- The trace batches.
  have htrace : ∀ (width : ℕ → ℕ) (np : ℕ) (cols : ℕ → ℕ → K[X])
      (mats' : ℕ → List (Merkle.Matrix F)),
      (∀ p ∈ (activeIndices w.active).zipIdx, ∀ col,
        (cols p.2 col).natDegree < 2 ^ w.logDegrees.getD p.2 0) →
      (∀ p ∈ (activeIndices w.active).zipIdx, ∀ col, ∀ x ∈ baseField M,
        (cols p.2 col).eval x ∈ baseField M) →
      (∀ p ∈ (activeIndices w.active).zipIdx, (mats' 0)[p.2]? = some
        (ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD p.2 0) (width p.1) (cols p.2))) →
      (traceShapes (activeIndices w.active) w.logDegrees width np)[mi]? = some ms →
      (∀ col < ms.width, (cols mi col).degree < ((2 ^ ms.logDegree : ℕ) : WithBot ℕ)) ∧
        ∀ i, (((mats' 0).getD mi ⟨0, 0, fun _ => #[]⟩).row i).size = ms.width ∧
          ∀ col < ms.width,
            M.base.toModel ((((mats' 0).getD mi ⟨0, 0, fun _ => #[]⟩).row i).getD col 0) =
              (cols mi col).eval (M.cosetPoint (ms.logDegree + sys.fri.logBlowup) i) := by
    intro width np cols mats' hdeg hmem hmats h
    obtain ⟨ci, hp, rfl⟩ := exists_of_getElem?_map_zipIdx h
    refine ⟨fun col _ => degree_lt_of_natDegree_lt (hdeg _ hp col), fun i => ?_⟩
    rw [hdflt (hmats _ hp)]
    exact ldeMatrix_row M _ _ _ _ (hmem _ hp) i
  have hmatsOf : ∀ (f : ℕ × ℕ → Merkle.Matrix F) (p : ℕ × ℕ),
      p ∈ (activeIndices w.active).zipIdx →
        ((activeIndices w.active).zipIdx.map f)[p.2]? = some (f p) := by
    rintro f ⟨ci, pos⟩ hp
    have := getElem?_map_zipIdx f hp
    rwa [List.getElem?_toArray] at this
  simp only [starkShapePinned] at hb
  match b, hb with
  | 0, hb =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
      Option.some.injEq] at hb
    subst hb
    exact htrace _ 3 P.main (fun _ => stage1Mats M sys w P)
      (fun p hp col => (hP.deg αK p hp col).1) (fun p hp col x hx => (hP.mem αK p hp col x hx).1)
      (fun p hp => by unfold stage1Mats; exact hmatsOf _ p hp) hm
  | 1, hb =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact htrace _ 2 (P.stage2 βK γK acc) (fun _ => stage2Mats M sys w P βK γK acc)
      (fun p hp col => (hP.deg αK p hp col).2.1)
      (fun p hp col x hx => (hP.mem αK p hp col x hx).2.1)
      (fun p hp => by unfold stage2Mats; exact hmatsOf _ p hp) hm
  | 2, hb =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact htrace _ 1 (P.quotient βK γK acc αK) (fun _ => quotientMats M sys w P βK γK acc αK)
      (fun p hp col => (hP.deg αK p hp col).2.2)
      (fun p hp col x hx => (hP.mem αK p hp col x hx).2.2)
      (fun p hp => by unfold quotientMats; exact hmatsOf _ p hp) hm
  | b + 3, hb =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hb
    have hb' : b = 0 ∧ mats = fixedShapesPinned sys (activeIndices w.active) w.logDegrees := by
      cases hc : sys.preprocessedCommit with
      | none => rw [hc] at hb; simp at hb
      | some c =>
        rw [hc] at hb
        cases b with
        | zero => simpa using hb.symm
        | succ b => simp at hb
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨ci, hci, hlog, hwidth⟩ := getElem?_fixedShapesPinned hT hw hm
    have hmem := (mem_fixedCircuits sys).mp (List.mem_of_getElem? hci)
    have hpoly : ∀ col, (shardCommitted M sys T w P βK γK acc αK).poly 3 mi col =
        fixedInterp M T ci col := by
      intro col
      simp only [shardCommitted, fixedCol, List.getD_eq_getElem?_getD, hci, Option.getD_some,
        hmem.2, ↓reduceIte]
    have hrow : ∀ i, (shardCommitted M sys T w P βK γK acc αK).row 3 mi i =
        ((fixedMatrix M sys.fri.logBlowup T ci
          (sys.circuits.getD ci default).preprocessedWidth).row i).map (baseOf M) := by
      intro i
      simp only [shardCommitted]
      rw [hdflt (getElem?_fixedMatsF M sys T hci)]
      rfl
    have htwo := fixedLog_le hT hmem.2
    refine ⟨fun col _ => ?_, fun i => ⟨?_, fun col hcol => ?_⟩⟩
    · rw [hpoly, hlog]
      exact degree_fixedInterp_lt M T ci col (by omega)
    · rw [hrow, Array.size_map, hwidth]
      simp [fixedMatrix]
    · rw [hwidth] at hcol
      rw [hrow, hpoly, hlog]
      simp only [fixedMatrix]
      rw [getD_map_of_lt (baseOf M) _ (by simpa using hcol) 0 0, getD_ofFn _ hcol]
      refine toModel_baseOf M (eval_interpolate_mem (baseField M) (fun r _ => ?_)
        (fun r _ => ⟨_, rfl⟩) (cosetPoint_mem_baseField M _ _))
      exact (baseField M).pow_mem ⟨_, rfl⟩ r

end Committed

end Cryptix.CertiFRI.Exec.Stark
