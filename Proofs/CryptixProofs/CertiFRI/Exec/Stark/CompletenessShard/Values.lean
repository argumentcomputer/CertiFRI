import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Committed

/-!
# The claimed values of the honest proof

Every value of the pinned opening claims of the honest proof is, in the model, the value at its
opening point of the polynomial of its column behind the commitments (`shardCommitted`): the
rows opened at `ζ` and at its successor are `openRow`s of the columns, and the values at the
pinning point are those the prover sent (`honestPins`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Arrays -/

section Arrays

variable {α : Type}

theorem extract_append_size_left (a b : Array α) : (a ++ b).extract 0 a.size = a := by
  ext i hi1 hi2
  · simp
  · simp only [Array.getElem_extract, Nat.zero_add]
    rw [Array.getElem_append_left hi2]

theorem extract_append_size_right (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  ext i hi1 hi2
  · simp
  · simp only [Array.getElem_extract]
    rw [Array.getElem_append_right (by omega)]
    simp

theorem extract_append_of_size_left {a b : Array α} {s : ℕ} (h : a.size = s) :
    (a ++ b).extract 0 s = a := by
  subst h; exact extract_append_size_left a b

theorem extract_append_of_size_right {a b : Array α} {s : ℕ} (h : a.size = s) :
    (a ++ b).extract s (a ++ b).size = b := by
  subst h; exact extract_append_size_right a b

/-- An opening point of the claims about a matrix comes with the row at its position. -/
theorem exists_of_mem_matrixOpening {EF : Type} {k : ℕ} {pts : List EF}
    {rows : Array (Array EF)} {po : PointOpening EF}
    (h : po ∈ (matrixOpening k pts rows).points) :
    ∃ i : ℕ, pts[i]? = some po.point ∧ rows[i]? = some po.values := by
  simp only [matrixOpening, List.mem_toArray, List.mem_map] at h
  obtain ⟨⟨x, row⟩, hmem, rfl⟩ := h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
  rw [List.getElem?_zip_eq_some] at hi
  exact ⟨i, hi.1, by rw [← Array.getElem?_toList]; exact hi.2⟩

end Arrays

/-! ## Good rows -/

section Rows

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (M : StarkModel F EF K)

/-- A row of claimed values lists, in the model, the values of the columns `cols` at `x`. -/
def RowGood (cols : ℕ → K[X]) (x : K) (row : Array EF) : Prop :=
  ∀ j < row.size, M.ext.toModel (row.getD j 0) = (cols j).eval x

theorem rowGood_openRow (width : ℕ) (cols : ℕ → K[X]) (x : K) :
    RowGood M cols x (openRow M width cols x) := fun j hj =>
  toModel_getD_openRow M width cols x (by rwa [size_openRow] at hj) 0

/-- The successor of a point, in the model. -/
theorem toModel_nextPoint (k : ℕ) (ζ : EF) :
    M.ext.toModel (nextPoint (F := F) k ζ) = M.ext.toModel ζ * M.gen k := by
  rw [nextPoint, M.ext.map_mul, M.embed]
  rfl

/-- **Claims about a matrix whose rows are good at their points.** -/
theorem value_of_rowsGood {k : ℕ} {pts : List EF} {rows : Array (Array EF)}
    {cols : ℕ → K[X]}
    (h : ∀ (i : ℕ) pt row, pts[i]? = some pt → rows[i]? = some row →
      RowGood M cols (M.ext.toModel pt) row)
    {po : PointOpening EF} (hpo : po ∈ (matrixOpening k pts rows).points) {j : ℕ}
    (hj : j < po.values.size) :
    M.ext.toModel (po.values.getD j 0) = (cols j).eval (M.ext.toModel po.point) := by
  obtain ⟨i, hpt, hrow⟩ := exists_of_mem_matrixOpening hpo
  exact h i _ _ hpt hrow j hj

end Rows

/-! ## The values -/

section Values

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

omit [DecidableEq K] in
/-- **The claimed values of the honest proof are the values of its columns.** -/
theorem value_openingClaimsPinned_skeleton {IP CP : Type}
    (hrank : rankOk sys = true) (w : ShardWitness F) (P : ShardPolys K) (βK γK acc αK : K) (ζ z0 : EF) (stage2 quot : D)
    (op : FriProof F EF D IP CP) {b mi : ℕ} {c : CommitmentOpening EF D} {m : MatrixOpening EF}
    {po : PointOpening EF}
    (hc : (openingClaimsPinned sys
      (shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ) stage2 quot op) ζ z0
      (honestPins M sys T w P (M.ext.toModel z0)))[b]? = some c)
    (hm : c.matrices[mi]? = some m) (hpo : po ∈ m.points) {j : ℕ} (hj : j < po.values.size) :
    M.ext.toModel (po.values.getD j 0) =
      ((shardCommitted M sys T w P βK γK acc αK).poly b mi j).eval (M.ext.toModel po.point) := by
  set ζK := M.ext.toModel ζ
  set z0K := M.ext.toModel z0
  set prf := shardSkeleton M sys T commitIn w P βK γK acc αK ζK stage2 quot op
  set pins := honestPins M sys T w P z0K
  have hpins : ∀ {ci pos : ℕ}, (ci, pos) ∈ (activeIndices w.active).zipIdx →
      pins.getD pos #[] = openRow M (pinnedFixedWidth sys ci) (fixedCol M sys T ci) z0K ++
        openRow M (sys.circuits.getD ci default).mainWidth (P.main pos) z0K := by
    intro ci pos hp
    exact getD_map_zipIdx_toArray _ hp _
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
  have hgood3 : ∀ (cols : ℕ → K[X]) (width k : ℕ) (r2 : Array EF), RowGood M cols z0K r2 →
      ∀ (i : ℕ) (pt : EF) (row : Array EF),
      [ζ, nextPoint (F := F) k ζ, z0][i]? = some pt →
      (#[openRow M width cols ζK, openRow M width cols (ζK * M.gen k)].push r2)[i]? =
        some row →
      RowGood M cols (M.ext.toModel pt) row := by
    intro cols width k r2 h2 i pt row hpt hrow
    match i, hpt, hrow with
    | 0, hpt, hrow => exact hgood2 cols width k 0 pt row hpt hrow
    | 1, hpt, hrow => exact hgood2 cols width k 1 pt row hpt hrow
    | 2, hpt, hrow =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpt
      simp only [Array.push, List.getElem?_toArray, List.concat_eq_append, List.cons_append,
        List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hrow
      subst hpt hrow
      exact h2
    | i + 3, hpt, _ => simp at hpt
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
  simp only [openingClaimsPinned] at hc
  match b, hc with
  | 0, hc =>
    rw [Array.getElem?_append_left (by simp)] at hc
    simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    refine htraces _ P.main (fun p hp po hpo j hj => ?_) hm
    refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
    have hp' : (p.1, p.2) ∈ (activeIndices w.active).zipIdx := hp
    rw [hstage1 p hp] at hrow
    refine hgood3 _ _ _ _ ?_ i pt row hpt hrow
    rw [hpins hp', extract_append_of_size_right (size_openRow M _ _ _)]
    exact rowGood_openRow M _ _ _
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
          refine hgood3 _ _ _ _ ?_ i pt row hpt hrow
          rw [hpins hp, extract_append_of_size_left (size_openRow M _ _ _)]
          exact rowGood_openRow M _ _ _
        | none =>
          rw [hidx, Option.some.injEq] at hg
          subst hg
          refine value_of_rowsGood M (fun i pt row hpt hrow => ?_) hpo hj
          rw [preprocessedRows_skeleton_inactive M sys T commitIn w P βK γK acc αK ζK stage2
            quot op hrank hmem.1 hmem.2 (List.idxOf?_eq_none_iff.mp hidx)] at hrow
          exact hgood1 _ _ i pt row hpt hrow

end Values

end Cryptix.CertiFRI.Exec.Stark
