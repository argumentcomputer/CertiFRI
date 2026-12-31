import CryptixProofs.CertiAkita.CoordinateAssemble

/-!
# Eight-coordinate special soundness for the deployed response equations

Each accepted neighbor changes exactly one slot relative to the common
anchor. All are checked on the very same opening statement. Even before
the re-encoding check, the candidate grid has the announced evaluation.
A successful extractor output also has the exact original commitment.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticRoot (Point)
open OuterAir OuterAir.FirstFold
open QuadraticResponse (Challenges Response)

structure Fork (s : Setup) (cm : Commitment) (r : Request) (p : Point) (o : Opening)
    (a : Challenges) (xs : Neighbors) : Prop where
  live : ∀ i, Sparse.Valid (a.get i)
  anchor : checkRows s cm r p o a = true
  others : ∀ i, Sparse.Valid ((xs.get i).1.get i)
  vary : apart a xs
  accepted : ∀ i, checkRows s cm r p (Paired.again o (xs.get i).2) (xs.get i).1 = true

variable {s : Setup} {cm : Commitment} {r : Request} {p : Point} {o : Opening}
  {a : Challenges} {xs : Neighbors}

theorem Fork.all (h : Fork s cm r p o a xs) : AtAll s p o (restore a o.z xs) := by
  intro i
  obtain ⟨y,read,hy⟩ := Coordinate.accepted (h.live i) (h.others i) (h.vary i)
    h.anchor (h.accepted i)
  have eq := ((block_iff ..).mp read).2
  rw [restore,get_ofFn,eq]
  exact hy

theorem Fork.grid (h : Fork s cm r p o a xs) :
    let ys := restore a o.z xs
    let g := assemble ys
    restore? a o.z xs = some ys ∧
    o.partials = QuadraticRoot.partials g p ∧
    r.value = eval r.point (packed 9 (asTrace g)) ∧
    (canonical ys = true → commit s g = cm ∧ o.inputs = CommitBinding.blocks s g) :=
  ⟨(restore_iff ..).mpr ⟨h.vary,rfl⟩,partials h.all,value h.anchor h.all,
    fun ok => ⟨commitment h.anchor h.all ok,inputs h.all ok⟩⟩

theorem Fork.opened (h : Fork s cm r p o a xs) {g : Grid}
    (out : opening? a o.z xs = some g) :
    commit s g = cm ∧ o.inputs = CommitBinding.blocks s g ∧
    o.partials = QuadraticRoot.partials g p ∧
    r.value = eval r.point (packed 9 (asTrace g)) := by
  obtain ⟨ys,read,rfl,good⟩ := (opening_iff ..).mp out
  obtain ⟨made,part,claim,authenticated⟩ := h.grid
  cases Option.some.inj (made.symm.trans read)
  exact ⟨(authenticated good).1,(authenticated good).2,part,claim⟩

theorem Fork.output_or_recode (h : Fork s cm r p o a xs) :
    (∃ g, opening? a o.z xs = some g ∧ commit s g = cm ∧
      r.value = eval r.point (packed 9 (asTrace g))) ∨
    (opening? a o.z xs = none ∧ canonical (restore a o.z xs) = false) := by
  cases out : opening? a o.z xs with
  | none =>
    refine .inr ⟨rfl,Bool.eq_false_iff.mpr fun ok => ?_⟩
    have run := (opening_iff a o.z xs (assemble (restore a o.z xs))).mpr
      ⟨_,h.grid.1,rfl,ok⟩
    rw [out] at run
    cases run
  | some g =>
    have result := h.opened out
    exact .inl ⟨g,rfl,result.1,result.2.2.2⟩

end Cryptix.CertiAkita.Fp128.Coordinate
