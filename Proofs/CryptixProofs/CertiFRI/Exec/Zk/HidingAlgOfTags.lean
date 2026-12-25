import CryptixProofs.CertiFRI.Exec.TensorExec
import Cryptix.CertiFRI.Pcs
import Cryptix.CertiFRI.Stark.Verifier

/-!
# The opening groups of nested claims by `(batch, matrix, point)`

The opening points of nested claims are listed batch by batch, matrix by matrix, point by point;
the `q`-th is tagged by its batch, its matrix and its position among the points of the matrix.
The `q`-th opening group of the shape is the matrix of the `q`-th tag at the `q`-th point, and
the `q`-th point of the claims is the point of the tag.

* `ptTags`: the tags of a shape; `ptTags_nodup`, `mem_ptTags`;
* `getElem?_openingRefs`: the `q`-th opening group has the batch, matrix, height and width of
  the matrix of the `q`-th tag, and the point index `q`;
* `ptOf_claimPoints`: the `q`-th opening point of nested claims is point `p` of matrix `j` of
  batch `b`, for the `q`-th tag `(b, j, p)`;
* `gIdx`, `getElem_gIdx`, `gIdx_of_getElem`: the position in a list of opening groups of the
  group of point index `q`; in a level, groups have distinct point indices.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri

/-! ## Tags -/

section Tags

/-- The matrix `j` of batch `b` of a shape. -/
def shAt (sh : ClaimShape) (b j : ℕ) : MatrixShape := (sh.getD b []).getD j ⟨0, 0, 0⟩

/-- **The tags of the opening points of a shape**: `(batch, matrix, point)`, in order. -/
def ptTags (sh : ClaimShape) : List (ℕ × ℕ × ℕ) :=
  sh.zipIdx.flatMap fun bm => bm.1.zipIdx.flatMap fun jm =>
    (List.range jm.1.numPoints).map fun p => (bm.2, jm.2, p)

theorem shAt_of_mem {sh : ClaimShape} {mats : List MatrixShape} {b : ℕ}
    (hb : (mats, b) ∈ sh.zipIdx) {m : MatrixShape} {j : ℕ} (hj : (m, j) ∈ mats.zipIdx) :
    shAt sh b j = m := by
  rw [List.mem_zipIdx_iff_getElem?] at hb hj
  simp only [shAt, List.getD_eq_getElem?_getD, hb, Option.getD_some, hj]

/-- **The opening points of a shape are those of its tags.** -/
theorem pointRefs_eq_tags (lb : ℕ) (sh : ClaimShape) :
    pointRefs lb sh = (ptTags sh).map fun t =>
      ⟨t.1, t.2.1, (shAt sh t.1 t.2.1).logDegree + lb, (shAt sh t.1 t.2.1).width⟩ := by
  unfold pointRefs ptTags
  rw [List.map_flatMap]
  refine List.flatMap_congr fun bm hbm => ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun jm hjm => ?_
  rw [List.map_map]
  have e := shAt_of_mem (sh := sh) (b := bm.2) (j := jm.2) (mats := bm.1) (m := jm.1) hbm hjm
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [e]

theorem mem_ptTags {sh : ClaimShape} {t : ℕ × ℕ × ℕ} :
    t ∈ ptTags sh ↔ t.1 < sh.length ∧ t.2.1 < (sh.getD t.1 []).length ∧
      t.2.2 < (shAt sh t.1 t.2.1).numPoints := by
  obtain ⟨b, j, p⟩ := t
  simp only [ptTags, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨mats, b'⟩, hb, ⟨m, j'⟩, hj, p', hp, rfl, rfl, rfl⟩
    have hb' := hb
    rw [List.getElem?_eq_some_iff] at hb'
    obtain ⟨hlt, -⟩ := hb'
    have hj' := hj
    rw [List.getElem?_eq_some_iff] at hj'
    obtain ⟨hjlt, -⟩ := hj'
    simp only [List.getD_eq_getElem?_getD, hb, Option.getD_some]
    refine ⟨hlt, hjlt, ?_⟩
    simp only [shAt, List.getD_eq_getElem?_getD, hb, Option.getD_some, hj]
    exact hp
  · rintro ⟨hb, hj, hp⟩
    have hj' : j < sh[b].length := by simpa [hb] using hj
    refine ⟨(sh[b], b), by simp [hb], ((sh[b])[j], j), by simp, p, ?_, rfl, rfl, rfl⟩
    simpa [shAt, hb, hj'] using hp

theorem nodup_flatMap_zipIdx {α β : Type} (key : β → ℕ) (f : α × ℕ → List β)
    (hf : ∀ x, (f x).Nodup) (hk : ∀ x, ∀ y ∈ f x, key y = x.2) :
    ∀ (l : List α) (s : ℕ), ((l.zipIdx s).flatMap f).Nodup
  | [], _ => by simp
  | a :: l, s => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.nodup_append]
    refine ⟨hf _, nodup_flatMap_zipIdx key f hf hk l (s + 1), fun y hy y' hy' e => ?_⟩
    obtain ⟨x, hx, hy'⟩ := List.mem_flatMap.mp hy'
    have h1 := hk _ y hy
    have h2 := hk _ y' hy'
    have h3 := (List.mem_zipIdx hx).1
    subst e
    simp only at h1
    omega

theorem ptTags_nodup (sh : ClaimShape) : (ptTags sh).Nodup := by
  refine nodup_flatMap_zipIdx (fun t => t.1) _ (fun bm => ?_) (fun bm y hy => ?_) sh 0
  · refine nodup_flatMap_zipIdx (fun t => t.2.1) _ (fun jm => ?_) (fun jm y hy => ?_) _ 0
    · exact List.nodup_range.map fun a b h => by simpa using h
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
      rfl
  · obtain ⟨jm, -, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    rfl

end Tags

/-! ## The opening points of nested claims by tag -/

section Claims

variable {EF D : Type}

/-- The opening points of nested claims with their tags. -/
def ptTagsC (claims : Array (CommitmentOpening EF D)) : List ((ℕ × ℕ × ℕ) × EF) :=
  claims.toList.zipIdx.flatMap fun cb => cb.1.matrices.toList.zipIdx.flatMap fun mj =>
    mj.1.points.toList.zipIdx.map fun pp => ((cb.2, mj.2, pp.2), pp.1.point)

theorem flatMap_zipIdx_fst {α β : Type} (g : α → List β) (l : List α) (k : ℕ) :
    (l.zipIdx k).flatMap (fun x => g x.1) = l.flatMap g := by
  conv_rhs => rw [← List.zipIdx_map_fst k l]
  rw [List.flatMap_map]

theorem map_fst_ptTagsC (claims : Array (CommitmentOpening EF D)) :
    (ptTagsC claims).map Prod.fst = ptTags (claimShape claims) := by
  unfold ptTagsC ptTags claimShape
  rw [List.map_flatMap, List.zipIdx_map, List.flatMap_map]
  refine List.flatMap_congr fun cb _ => ?_
  rw [List.map_flatMap, Prod.map_fst, Prod.map_snd, List.zipIdx_map, List.flatMap_map]
  refine List.flatMap_congr fun mj _ => ?_
  rw [List.map_map, Prod.map_fst, Prod.map_snd]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem map_snd_ptTagsC (claims : Array (CommitmentOpening EF D)) :
    (ptTagsC claims).map Prod.snd = (claimPoints claims).toList := by
  unfold ptTagsC claimPoints
  rw [List.toList_toArray, List.map_flatMap]
  conv_rhs => rw [← flatMap_zipIdx_fst _ _ 0]
  refine List.flatMap_congr fun cb _ => ?_
  rw [List.map_flatMap]
  conv_rhs => rw [← flatMap_zipIdx_fst _ _ 0]
  refine List.flatMap_congr fun mj _ => ?_
  rw [List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 mj.1.points.toList, List.map_map]
  rfl

theorem of_mem_ptTagsC {claims : Array (CommitmentOpening EF D)} {b j p : ℕ} {x : EF}
    (h : ((b, j, p), x) ∈ ptTagsC claims) :
    ∃ c m po, claims[b]? = some c ∧ c.matrices[j]? = some m ∧ m.points[p]? = some po ∧
      po.point = x := by
  simp only [ptTagsC, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
    List.mem_zipIdx_iff_getElem?] at h
  obtain ⟨⟨c, b'⟩, hc, ⟨m, j'⟩, hm, ⟨po, p'⟩, hpo, ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩ := h
  simp only [Array.getElem?_toList] at hc hm hpo
  exact ⟨c, m, po, hc, hm, hpo, rfl⟩

/-- **The `q`-th opening point of nested claims is the point of its tag.** -/
theorem claimPoints_of_tag {claims : Array (CommitmentOpening EF D)} {q b j p : ℕ}
    (hq : (ptTags (claimShape claims))[q]? = some (b, j, p)) :
    ∃ c m po, claims[b]? = some c ∧ c.matrices[j]? = some m ∧ m.points[p]? = some po ∧
      (claimPoints claims)[q]? = some po.point := by
  rw [← map_fst_ptTagsC, List.getElem?_map] at hq
  obtain ⟨⟨t, x⟩, hx, ht⟩ := Option.map_eq_some_iff.mp hq
  simp only at ht
  subst ht
  obtain ⟨c, m, po, hc, hm, hpo, rfl⟩ := of_mem_ptTagsC (List.mem_of_getElem? hx)
  refine ⟨c, m, po, hc, hm, hpo, ?_⟩
  rw [← Array.getElem?_toList, ← map_snd_ptTagsC, List.getElem?_map, hx]
  rfl

end Claims

/-! ## The opening groups by tag -/

section Groups

theorem getElem?_openingRefs_go (ps : List PointRef) :
    ∀ (pi vs q : ℕ), ((openingRefs.go ps pi vs)[q]?).map
        (fun o => (o.batch, o.matrix, o.logHeight, o.width, o.pointIdx)) =
      (ps[q]?).map fun p => (p.batch, p.matrix, p.logHeight, p.width, pi + q) := by
  induction ps with
  | nil => intro _ _ _; rfl
  | cons p ps ih =>
    intro pi vs q
    cases q with
    | zero => simp [openingRefs.go]
    | succ q =>
      simp only [openingRefs.go, List.getElem?_cons_succ]
      rw [ih]
      simp only [Nat.add_assoc, Nat.add_comm 1 q]

theorem length_openingRefs (lb : ℕ) (sh : ClaimShape) :
    (openingRefs lb sh).length = (ptTags sh).length := by
  have h : ∀ (ps : List PointRef) (pi vs : ℕ), (openingRefs.go ps pi vs).length = ps.length := by
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons p ps ih => intro pi vs; simp [openingRefs.go, ih]
  rw [openingRefs, h, pointRefs_eq_tags, List.length_map]

/-- **The `q`-th opening group of a shape** is the matrix of the `q`-th tag at point index
`q`. -/
theorem getElem?_openingRefs {lb : ℕ} {sh : ClaimShape} {q : ℕ} {o : OpeningRef}
    (ho : (openingRefs lb sh)[q]? = some o) :
    ∃ b j p, (ptTags sh)[q]? = some (b, j, p) ∧ o.batch = b ∧ o.matrix = j ∧
      o.logHeight = (shAt sh b j).logDegree + lb ∧ o.width = (shAt sh b j).width ∧
      o.pointIdx = q := by
  have h := getElem?_openingRefs_go (pointRefs lb sh) 0 0 q
  rw [← openingRefs, ho, pointRefs_eq_tags, List.getElem?_map] at h
  cases ht : (ptTags sh)[q]? with
  | none => simp [ht] at h
  | some t =>
    obtain ⟨b, j, p⟩ := t
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq, zero_add] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨b, j, p, rfl, h1, h2, h3, h4, h5⟩

/-- The `q`-th opening group of a shape, for a tag at `q`. -/
theorem exists_openingRefs_of_tag {lb : ℕ} {sh : ClaimShape} {q : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : (ptTags sh)[q]? = some t) : ∃ o, (openingRefs lb sh)[q]? = some o := by
  have hq : q < (openingRefs lb sh).length := by
    rw [length_openingRefs]
    exact (List.getElem?_eq_some_iff.mp ht).1
  exact ⟨_, List.getElem?_eq_getElem hq⟩

theorem pointIdx_nodup (lb : ℕ) (sh : ClaimShape) :
    ((openingRefs lb sh).map (·.pointIdx)).Nodup := by
  have e : (openingRefs lb sh).map (·.pointIdx) = List.range (openingRefs lb sh).length := by
    refine List.ext_getElem (by simp) fun q h1 h2 => ?_
    have h1' : q < (openingRefs lb sh).length := by simpa using h1
    obtain ⟨b, j, p, -, -, -, -, -, hp⟩ :=
      getElem?_openingRefs (List.getElem?_eq_getElem h1')
    simp [hp]
  rw [e]
  exact List.nodup_range

/-- The position in a list of opening groups of the group of point index `q`. -/
def gIdx (l : List OpeningRef) (q : ℕ) : ℕ := l.findIdx fun o => o.pointIdx == q

theorem gIdx_spec {l : List OpeningRef} {q : ℕ} {o : OpeningRef} (ho : o ∈ l)
    (hq : o.pointIdx = q) :
    ∃ h : gIdx l q < l.length, (l[gIdx l q]'h).pointIdx = q := by
  have hlt : gIdx l q < l.length :=
    List.findIdx_lt_length_of_exists ⟨o, ho, by simp [hq]⟩
  exact ⟨hlt, beq_iff_eq.mp (List.findIdx_getElem (w := hlt))⟩

/-- **The position of a group in a list of groups of distinct point indices.** -/
theorem gIdx_of_getElem {l : List OpeningRef} (hnd : (l.map (·.pointIdx)).Nodup) {k : ℕ}
    (hk : k < l.length) : gIdx l (l[k]).pointIdx = k := by
  obtain ⟨hlt, hpt⟩ := gIdx_spec (List.getElem_mem hk) rfl
  have := (List.Nodup.getElem_inj_iff hnd (i := gIdx l (l[k]).pointIdx) (j := k)
    (hi := by simpa using hlt) (hj := by simpa using hk)).mp (by simpa using hpt)
  exact this

/-- In a level, opening groups have distinct point indices. -/
theorem pointIdx_nodup_level (lb : ℕ) (sh : ClaimShape) (lg j : ℕ) :
    ((levelOpenings lb sh lg j).map (·.pointIdx)).Nodup :=
  (pointIdx_nodup lb sh).sublist ((List.filter_sublist).map _)

end Groups

/-! ## The shape of nested claims -/

section Shape

variable {EF D : Type}

theorem length_claimShape (cs : Array (CommitmentOpening EF D)) :
    (claimShape cs).length = cs.size := by
  simp [claimShape]

theorem length_getD_claimShape {cs : Array (CommitmentOpening EF D)} {b : ℕ}
    {co : CommitmentOpening EF D} (hb : cs[b]? = some co) :
    ((claimShape cs).getD b []).length = co.matrices.size := by
  simp [claimShape, List.getD_eq_getElem?_getD, hb]

theorem shAt_claimShape {cs : Array (CommitmentOpening EF D)} {b j : ℕ}
    {co : CommitmentOpening EF D} (hb : cs[b]? = some co) {m : MatrixOpening EF}
    (hj : co.matrices[j]? = some m) :
    shAt (claimShape cs) b j = ⟨m.logDegree, claimedWidth m, m.points.size⟩ := by
  simp [shAt, claimShape, List.getD_eq_getElem?_getD, hb, hj]

theorem size_points_matrixOpening (k : ℕ) (pts : List EF) (rows : Array (Array EF)) :
    (Stark.matrixOpening k pts rows).points.size = min pts.length rows.size := by
  simp [Stark.matrixOpening]

theorem point_matrixOpening {k : ℕ} {pts : List EF} {rows : Array (Array EF)} {p : ℕ}
    (hp : p < rows.size) :
    ((Stark.matrixOpening k pts rows).points[p]?).map (·.point) = pts[p]? := by
  simp only [Stark.matrixOpening, List.getElem?_toArray, List.getElem?_map, List.zip_eq_zipWith,
    List.getElem?_zipWith,
    Array.getElem?_toList, Array.getElem?_eq_getElem hp]
  cases pts[p]? <;> rfl

theorem claimedWidth_matrixOpening {k : ℕ} {e : EF} {pts : List EF} {r : Array EF}
    {rows : Array (Array EF)} :
    claimedWidth (Stark.matrixOpening k (e :: pts) (#[r] ++ rows)) = r.size := by
  simp [claimedWidth, Stark.matrixOpening]

end Shape

end Cryptix.CertiFRI.Zk.WholeProof
