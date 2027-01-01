import CryptixProofs.CertiAkita.DirectPairCheckShape

/-!
# Checking the supplied row evidence

The finite scans compare stored coefficients, test the centered
bound on every difference and compare all coefficients of the two
packed matrix products. The checked shape and setup length establish
that all matrix accesses are present.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F scalar)
open QuadSuccessor (Columns RowConflict)

namespace Check

variable {n d : ℕ}

def every (n : ℕ) (test : Fin n → Bool) := (List.finRange n).all test

theorem every_iff (test : Fin n → Bool) :
    every n test = true ↔ ∀ i, test i = true := by
  simp [every,List.all_eq_true]

def equalColumns (x y : Columns d n) :=
  every n fun i => every d fun j => decide (x i j = y i j)

theorem equalColumns_iff (x y : Columns d n) : equalColumns x y = true ↔ x = y := by
  simp only [equalColumns,every_iff,decide_eq_true_eq]
  exact ⟨fun h => funext fun i => funext (h i),fun h => h ▸ fun _ _ => rfl⟩

def centered (x y : F) : ℕ :=
  let z := (x-y).val
  min z (p-z)

theorem centered_eq (x y : F) :
    centered x y = (scalar x - scalar y).valMinAbs.natAbs := by
  rw [← QuadField.scalar_sub,ZMod.valMinAbs_natAbs_eq_min]
  rfl

def short (bound : ℕ) (x y : Columns d n) :=
  every n fun i => every d fun j => decide (centered (x i j) (y i j) ≤ bound)

theorem short_iff (bound : ℕ) (x y : Columns d n) :
    short bound x y = true ↔
      ∀ i j, (scalar (x i j) - scalar (y i j)).valMinAbs.natAbs ≤ bound := by
  simp only [short,every_iff,decide_eq_true_eq,centered_eq]

def agree (A : RingMatrix p d 1 n) (x y : Columns d n) :=
  let a := Poly.Packed.row (A 0) x
  let b := Poly.Packed.row (A 0) y
  every d fun i => decide (a.get i = b.get i)

theorem agree_iff (A : RingMatrix p d 1 n) (x y : Columns d n) :
    agree A x y = true ↔ Poly.action A x 0 = Poly.action A y 0 := by
  rw [agree,every_iff]
  simp only [decide_eq_true_eq]
  have atIndex (i : Fin d) :
      (Poly.Packed.row (A 0) x).get i = (Poly.Packed.row (A 0) y).get i ↔
      Poly.action A x 0 i = Poly.action A y 0 i := by
    change (Poly.Packed.row (A 0) x)[i.val] = (Poly.Packed.row (A 0) y)[i.val] ↔ _
    rw [Poly.Packed.row_correct A x 0 i,Poly.Packed.row_correct A y 0 i]
  simp only [atIndex]
  exact ⟨fun h => funext h,congrFun⟩

def row (s : Array F) (bound : ℕ) (x y : Columns d n) :=
  !equalColumns x y && short bound x y &&
    agree (Poly.setupMatrix (fun i => s.getD i 0) d 1 n) x y

theorem row_iff (s : Array F) (bound : ℕ) (x y : Columns d n) (room : n*d ≤ s.size) :
    row s bound x y = true ↔ SharedRow s x y bound := by
  simp only [row,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,equalColumns_iff,short_iff,agree_iff]
  constructor
  · rintro ⟨⟨diff,small⟩,same⟩
    exact ⟨QuadCompress.matrix_read room,⟨diff,same,small⟩⟩
  · rintro ⟨_,hit⟩
    exact ⟨⟨hit.different,hit.short⟩,hit.same⟩

end Check
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
