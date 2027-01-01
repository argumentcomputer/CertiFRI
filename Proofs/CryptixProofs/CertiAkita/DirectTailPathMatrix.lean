import CryptixProofs.CertiAkita.DirectTailPathBinary

/-!
# Matrix rows at each packed-tail outer coordinate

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

theorem pathDot_total (a : Profile) (s u : Array F) (start count : ℕ)
    (fit : (start+count)*256 ≤ offset a) (i : Fin 256) :
    total a u (fun xs => pathDot s start count (grid xs) i) = rowAction s u start count i := by
  have eq := grid_total a u (pathAction s start count i)
  simp only [pathAction_grid] at eq
  rw [eq]
  apply action_eq
  intro j k
  have room : offset a+73728 ≤ 2^Tail.variables a := (Sum.cube_room a).1
  exact grid_cell a u _ _ (by omega)

def pathSum (a : Profile) (s u : Array F) (k : ℕ) :=
  total a u (fun xs => pathWeight (spike k) a s (grid xs))

theorem pathSum_first (a : Profile) (s u : Array F) (i : Fin 256) :
    pathSum a s u i.val =
      rowAction s u (1024+16*blocks a) (8*(16*blocks a)) i := by
  simp only [pathSum,pathWeight,outerImage_first]
  rw [show 128*blocks a = 8*(16*blocks a) by omega]
  exact pathDot_total _ _ _ _ _ (by unfold offset;omega) _

theorem pathSum_second (a : Profile) (s u : Array F) (i : Fin 256) :
    pathSum a s u (304+i.val) = rowAction s u 1024 (8*(2*blocks a)) i := by
  have short : 16*blocks a ≤ 128*blocks a := by omega
  simp only [pathSum,pathWeight,outerImage_second _ _ _ _ _ short]
  rw [show 16*blocks a = 8*(2*blocks a) by omega]
  exact pathDot_total _ _ _ _ _ (by unfold offset;omega) _

theorem pathSum_zero (a : Profile) (s u : Array F) {k : ℕ}
    (gap : 256 ≤ k) (out : k < 304 ∨ 560 ≤ k) : pathSum a s u k = 0 := by
  simp only [pathSum,total,pathWeight,outerImage_zero _ _ _ _ _ _ _ gap out,
    zero_mul,Finset.sum_const_zero]

end Cryptix.CertiAkita.Direct.Tail.Rows
