import Cryptix.CertiFRI.Pcs
import CryptixProofs.CertiFRI.Exec.Setup

/-!
# Nested claims and the claims of their shape

For nested claims (`CommitmentOpening`), every opening point of their shape (`pointRefs`) and
every claim of their shape (`claimRefs`) names an opening point of a matrix of the claims, and,
for a claim, the value of one of its columns: the flat arrays `claimPoints` and `claimValues` hold
them at the positions `pointIdx` and `valueIdx`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Fri

variable {EF D : Type}

/-- The element at position `k` of block `i` of a `flatMap` is at position `k`
after the blocks before block `i`. -/
private theorem getElem?_flatMap_add' {α β : Type} (f : α → List β) {l : List α} {i k : ℕ}
    {a : α} {x : β} (hi : l[i]? = some a) (hk : (f a)[k]? = some x) :
    (l.flatMap f)[((l.take i).flatMap f).length + k]? = some x := by
  induction l generalizing i with
  | nil => cases hi
  | cons b l ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, List.flatMap_cons,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
      exact hk
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
        Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih hi

/-- A `flatMap` over indexed elements that does not read the index. -/
private theorem flatMap_zipIdx_fst' {α β : Type} (f : α → List β) (l : List α) (k : ℕ) :
    ((l.zipIdx k).flatMap fun x => f x.1) = l.flatMap f := by
  rw [← List.flatMap_map Prod.fst f, List.zipIdx_map_fst]

/-- In the list of the columns of the opening points `l` (indexed from `k`), column `col` of
the point of index `i` comes after the columns of the points before it. -/
private theorem valueIdx_of_getElem? (l : List PointRef) (k : ℕ) {v i col : ℕ} {p : PointRef}
    (h : ((l.zipIdx k).flatMap fun x : PointRef × ℕ =>
      (List.range x.1.width).map fun c => (x.1, x.2, c))[v]? = some (p, i, col)) :
    k ≤ i ∧ v = ((l.take (i - k)).map (·.width)).sum + col := by
  induction l generalizing k v with
  | nil => simp at h
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons] at h
    dsimp only at h
    by_cases hv : v < a.width
    · rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hv),
        List.getElem?_map, List.getElem?_range hv] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp
    · rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega),
        List.length_map, List.length_range] at h
      obtain ⟨hk, hv'⟩ := ih (k + 1) h
      refine ⟨by omega, ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
      rw [hj, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [show i - (k + 1) = j by omega] at hv'
      omega

/-- The opening points of nested claims, in the order batch, matrix, point,
each with the opening point of the shape of the claims at the same position. -/
private def pointPairs' (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    List (PointRef × PointOpening EF) :=
  claims.toList.zipIdx.flatMap fun c => c.1.matrices.toList.zipIdx.flatMap fun m =>
    m.1.points.toList.map fun po => (⟨c.2, m.2, m.1.logDegree + lb, claimedWidth m.1⟩, po)

/-- The first components of `pointPairs'` are the opening points of the shape
of the claims. -/
private theorem map_fst_pointPairs' (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    (pointPairs' lb claims).map Prod.fst = pointRefs lb (claimShape claims) := by
  rw [pointPairs', pointRefs, claimShape, List.zipIdx_map, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr ?_
  rintro ⟨c, b⟩ -
  simp only [Prod.map_apply, id]
  rw [List.zipIdx_map, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr ?_
  rintro ⟨m, mi⟩ -
  simp only [Prod.map_apply, id, List.map_map]
  rw [← Array.length_toList, ← List.map_const']
  rfl

/-- A `flatMap` over the second components of `pointPairs'` is one over the
opening points of the claims. -/
private theorem flatMap_snd_pointPairs' {β : Type} (lb : ℕ)
    (claims : Array (CommitmentOpening EF D)) (g : PointOpening EF → List β) :
    ((pointPairs' lb claims).flatMap fun x => g x.2) =
      claims.toList.flatMap fun c => c.matrices.toList.flatMap fun m =>
        m.points.toList.flatMap g := by
  rw [pointPairs', List.flatMap_assoc, ← flatMap_zipIdx_fst'
    (fun c : CommitmentOpening EF D => c.matrices.toList.flatMap fun m =>
      m.points.toList.flatMap g) claims.toList 0]
  refine List.flatMap_congr fun c _ => ?_
  rw [List.flatMap_assoc, ← flatMap_zipIdx_fst'
    (fun m : MatrixOpening EF => m.points.toList.flatMap g) c.1.matrices.toList 0]
  refine List.flatMap_congr fun m _ => ?_
  rw [List.flatMap_map]

/-- The opening points of nested claims are those of `pointPairs'`. -/
private theorem claimPoints_eq' (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    claimPoints claims = ((pointPairs' lb claims).map fun x => x.2.point).toArray := by
  rw [claimPoints, List.map_eq_flatMap, flatMap_snd_pointPairs' lb claims fun po => [po.point]]
  simp only [List.map_eq_flatMap]

/-- The claimed values of nested claims are those of `pointPairs'`. -/
private theorem claimValues_eq' (lb : ℕ) (claims : Array (CommitmentOpening EF D)) :
    claimValues claims =
      ((pointPairs' lb claims).flatMap fun x => x.2.values.toList).toArray := by
  rw [claimValues, flatMap_snd_pointPairs' lb claims fun po => po.values.toList]

/-- With uniform widths, an opening point of the shape of nested claims has the
width of the values claimed at it. -/
private theorem width_of_mem_pointPairs' (lb : ℕ) {claims : Array (CommitmentOpening EF D)}
    (huni : widthsUniform claims = true) {x : PointRef × PointOpening EF}
    (hx : x ∈ pointPairs' lb claims) : x.1.width = x.2.values.size := by
  simp only [pointPairs', List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨c, b⟩, hc, ⟨m, mi⟩, hm, po, hpo, rfl⟩ := hx
  simp only [widthsUniform, Array.all_eq_true_iff_forall_mem, beq_iff_eq] at huni
  exact (huni c
    (Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc))) m
    (Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm))) po
    (Array.mem_toList_iff.mp hpo)).symm

/-- An element of `pointPairs'` pairs an opening point of a matrix of the claims with the
opening point of the shape for that matrix. -/
private theorem exists_of_mem_pointPairs' (lb : ℕ) {claims : Array (CommitmentOpening EF D)}
    {x : PointRef × PointOpening EF} (hx : x ∈ pointPairs' lb claims) :
    ∃ c m, claims[x.1.batch]? = some c ∧ c.matrices[x.1.matrix]? = some m ∧ x.2 ∈ m.points ∧
      x.1.logHeight = m.logDegree + lb := by
  simp only [pointPairs', List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨c, b⟩, hc, ⟨m, mi⟩, hm, po, hpo, rfl⟩ := hx
  rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hc hm
  exact ⟨c, m, hc, hm, Array.mem_toList_iff.mp hpo, rfl⟩

/-- With uniform widths, the values at the first `P` opening points of nested claims are as
many as the columns of the first `P` opening points of their shape. -/
private theorem sum_take_pointRefs (lb : ℕ) {claims : Array (CommitmentOpening EF D)}
    (huni : widthsUniform claims = true) (P : ℕ) :
    (((pointRefs lb (claimShape claims)).take P).map (·.width)).sum =
      (((pointPairs' lb claims).take P).flatMap fun x => x.2.values.toList).length := by
  rw [← map_fst_pointPairs', List.length_flatMap, ← List.map_take, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rw [Function.comp_apply, Array.length_toList]
  exact width_of_mem_pointPairs' lb huni (List.mem_of_mem_take hx)

/-- With uniform widths, nested claims have one claimed value per claim of their shape. -/
theorem size_claimValues_of_uniform (lb : ℕ) (claims : Array (CommitmentOpening EF D))
    (huni : widthsUniform claims = true) :
    (claimValues claims).size = (claimRefs lb (claimShape claims)).length := by
  have h := sum_take_pointRefs lb huni (pointPairs' lb claims).length
  rw [List.take_length, List.take_of_length_le
    (by rw [← map_fst_pointPairs', List.length_map])] at h
  rw [claimValues_eq' lb, List.size_toArray, ← h, claimRefs, List.length_map, List.length_zipIdx,
    List.length_flatMap, ← List.zipIdx_map_fst 0 (pointRefs lb (claimShape claims)),
    List.map_map, List.zipIdx_map_fst]
  simp only [List.length_map, List.length_range, Function.comp_def]

/-- **Every opening point of the shape of nested claims is an opening point of the claims**, of
a matrix of the committed height of the point, at the same position of `claimPoints`. -/
theorem exists_opening_of_getElem?_pointRefs (lb : ℕ) (claims : Array (CommitmentOpening EF D))
    {P : ℕ} {p : PointRef} (hp : (pointRefs lb (claimShape claims))[P]? = some p) (dflt : EF) :
    ∃ c m po, claims[p.batch]? = some c ∧ c.matrices[p.matrix]? = some m ∧ po ∈ m.points ∧
      p.logHeight = m.logDegree + lb ∧ (claimPoints claims).getD P dflt = po.point := by
  rw [← map_fst_pointPairs', List.getElem?_map] at hp
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨c, m, hc, hm, hpo, hh⟩ := exists_of_mem_pointPairs' lb (List.mem_of_getElem? hx)
  refine ⟨c, m, x.2, hc, hm, hpo, hh, ?_⟩
  rw [claimPoints_eq' lb, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    hx]
  rfl

/-- **Every claim of the shape of nested claims with uniform widths is a claimed value**: the
value of column `col` at an opening point of the matrix `matrix` of the commitment `batch`, read
at the positions `pointIdx` and `valueIdx` of the flat arrays. -/
theorem exists_opening_of_mem_claimRefs (lb : ℕ) (claims : Array (CommitmentOpening EF D))
    (huni : widthsUniform claims = true) {r : ClaimRef}
    (hr : r ∈ claimRefs lb (claimShape claims)) (dflt : EF) :
    ∃ c m po, claims[r.batch]? = some c ∧ c.matrices[r.matrix]? = some m ∧ po ∈ m.points ∧
      r.logHeight = m.logDegree + lb ∧ r.col < po.values.size ∧
      (claimPoints claims).getD r.pointIdx dflt = po.point ∧
      (claimValues claims).getD r.valueIdx dflt = po.values.getD r.col dflt := by
  have hv : r.valueIdx =
      (((pointRefs lb (claimShape claims)).take r.pointIdx).map (·.width)).sum + r.col := by
    have hr' := hr
    simp only [claimRefs, List.mem_map, List.mem_zipIdx_iff_getElem?] at hr'
    obtain ⟨⟨⟨p, pi, col⟩, vi⟩, hx, rfl⟩ := hr'
    simpa using (valueIdx_of_getElem? _ 0 hx).2
  obtain ⟨p, hp, hb, hmat, hh, hcol⟩ := mem_claimRefs hr
  rw [← map_fst_pointPairs', List.getElem?_map] at hp
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hxm := List.mem_of_getElem? hx
  obtain ⟨c, m, hc, hm, hpo, hh'⟩ := exists_of_mem_pointPairs' lb hxm
  have hj : r.col < x.2.values.size := width_of_mem_pointPairs' lb huni hxm ▸ hcol
  refine ⟨c, m, x.2, hb ▸ hc, hmat ▸ hm, hpo, hh.trans hh', hj, ?_, ?_⟩
  · rw [claimPoints_eq' lb, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map, hx]
    rfl
  · rw [claimValues_eq' lb, Array.getD_eq_getD_getElem?, List.getElem?_toArray, hv,
      sum_take_pointRefs lb huni,
      getElem?_flatMap_add' _ hx (x := x.2.values[r.col])
        (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hj]),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]

end Cryptix.CertiFRI.Exec.Stark
