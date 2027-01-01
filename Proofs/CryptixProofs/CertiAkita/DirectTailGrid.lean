import CryptixProofs.CertiAkita.DirectTailRows

/-!
# Linear functionals on the shared 256-column grid

Evaluating the same linear functional on every Boolean corner
and summing with the witness entries is equivalent to applying it
to one grid. A coordinate inside the grid reads one physical cell.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable Grid grid powers rowDot rotate scalar scale sum)
open Product (bank cell corner)
open Product.Fold (Row Pick selectRow unpack assembleT)
open QuadTrace (convolution)
open QuadPartial (liftCarrier)

open Product.Fold (Panel panel panel_corner)

def weightedGrid (a : Profile) (u : Array F) : Panel :=
  ∑ i : Fin (2^Tail.variables a), cell u i.val • panel (grid (corner (Tail.variables a) i.val))

theorem grid_cell (a : Profile) (u : Array F) (i : ℕ) (j : Fin 256)
    (fit : i*256+j.val < 2^Tail.variables a) :
    weightedGrid a u i j = cell u (i*256+j.val) := by
  have wide : 8 ≤ Tail.variables a := by cases a <;> decide
  let k : Fin (2^Tail.variables a) := ⟨i*256+j.val,fit⟩
  simp only [weightedGrid,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [panel_corner wide k.isLt j fit,ite_eq_left rfl,mul_one]
  · intro r _ ne
    rw [panel_corner wide r.isLt j fit,ite_eq_right (fun eq => ne (Fin.ext eq)),mul_zero]

theorem grid_total (a : Profile) (u : Array F) (f : Panel →ₗ[L] L) :
    total a u (fun xs => f (panel (grid xs))) = f (weightedGrid a u) := by
  simp only [total,weightedGrid,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem total_add (a : Profile) (u : Array F) (f g : List E → L) :
    total a u (fun xs => f xs + g xs) = total a u f + total a u g := by
  simp only [total,add_mul,Finset.sum_add_distrib]

theorem total_sub (a : Profile) (u : Array F) (f g : List E → L) :
    total a u (fun xs => f xs - g xs) = total a u f - total a u g := by
  simp only [total,sub_mul,Finset.sum_sub_distrib]

end Cryptix.CertiAkita.Direct.Tail.Rows
