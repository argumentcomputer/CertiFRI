import CryptixProofs.CertiAkita.DirectTailPathMatrix

/-!
# All packed-tail compression rows on the same loaded array

Rows 0 through 303 check the predecessor image. The next 304 rows
check the opening image. The two projections are zero on the scalar,
response and contraction coordinates.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (F L)
open Reduction.Projection (grid)
open Product (cell)
open Product.Fold (Row selectRow order spike binary binaryAt binaryAt_first
  binaryAt_second binaryAt_zero outerImage_first outerImage_second outerImage_zero
  pathDot rowAction pathAction pathAction_grid action_eq at_first at_second
  first_order second_order evaluation_order image_order contraction_order)
open QuadSuccessor.Radix16.Fusion (PathIndex pathOrder)

def readPath (a : Profile) (s u : Array F) (k : ℕ) :=
  binaryAt (spike k) s (fun i => cell u (offset a+i)) - pathSum a s u k

theorem readPath_first (a : Profile) (s u : Array F) (j : PathIndex) :
    readPath a s u (pathOrder j).val = pathValue s (pathF a u) j := by
  have term := at_first (pathSum a s u) _ (pathSum_first a s u) (pathSum_zero a s u) j
  exact (congrArg₂ (·-·) (binaryAt_first j s (fun i => cell u (offset a+i))) term).trans
    (path_loaded a s u (16*blocks a) (1024+16*blocks a) 0 65536 j)

theorem readPath_second (a : Profile) (s u : Array F) (j : PathIndex) :
    readPath a s u (304+(pathOrder j).val) = pathValue s (pathH a u) j := by
  have term := at_second (pathSum a s u) _ (pathSum_second a s u) (pathSum_zero a s u) j
  exact (congrArg₂ (·-·) (binaryAt_second j s (fun i => cell u (offset a+i))) term).trans
    (path_loaded a s u (2*blocks a) 1024 32768 69632 j)

theorem readPath_zero (a : Profile) (s u : Array F) {k : ℕ} (hk : 608 ≤ k) :
    readPath a s u k = 0 := by
  rw [readPath,binaryAt_zero hk,pathSum_zero _ _ _ (by omega) (.inr (by omega)),sub_zero]

theorem path_selected (r : Row) (a : Profile) (s u : Array F) :
    readPath a s u (order r).val = pathSide a s u r := by
  rcases r with j|j|j|j|j <;> simp only [pathSide,Sum.elim_inl,Sum.elim_inr]
  · rw [first_order]
    exact readPath_first a s u j
  · rw [second_order]
    exact readPath_second a s u j
  · rw [evaluation_order]
    exact readPath_zero a s u (by decide)
  · rw [image_order]
    exact readPath_zero a s u (by omega)
  · rw [contraction_order]
    exact readPath_zero a s u (by omega)

private theorem reduce_total
    (f : (ℕ → L) → Array F → (ℕ → QuadField.E) → L)
    (g : (ℕ → L) → Profile → Array F → Reduction.Projection.Grid → L)
    (w : ℕ → L) (a : Profile) (s u : Array F) (x : L)
    (h : total a u (fun xs => f w s (bits a xs)) = x) :
    total a u (fun xs => f w s (bits a xs) - g w a s (grid xs)) =
      x - total a u (fun xs => g w a s (grid xs)) := by
  rw [total_sub,h]

private theorem readPath_total (a : Profile) (s u : Array F) (k : ℕ) :
    total a u (fun xs => binary (spike k) s (bits a xs) -
      pathWeight (spike k) a s (grid xs)) = readPath a s u k := by
  unfold readPath pathSum
  exact reduce_total binary pathWeight (spike k) a s u _ (binary_total (spike k) a s u)

theorem path_total (r : Row) (a : Profile) (s u : Array F) :
    total a u (fun xs => binary (selectRow r) s (bits a xs) -
      pathWeight (selectRow r) a s (grid xs)) = pathSide a s u r := by
  unfold selectRow
  exact (readPath_total a s u (order r).val).trans (path_selected r a s u)

end Cryptix.CertiAkita.Direct.Tail.Rows
