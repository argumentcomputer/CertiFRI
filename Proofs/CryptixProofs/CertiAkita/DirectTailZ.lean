import CryptixProofs.CertiAkita.DirectTailZPick
import CryptixProofs.CertiAkita.DirectTailRows

/-!
# Reading the stored response through every unbatched projection

Exactly the first 262,144 coordinates contribute. The coefficient
uses the low ten address bits. Its position is the next eight bits.
All terms use the same response tensor, before any range assumptions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable sum)
open Product (bank cell corner)
open Product.Fold (Pick Row selectRow responseRow responseZ responseMap response_at
  ResponseTensor limbWeight)

theorem z_address (a : Profile) (i : Fin 256) (k : Fin 1024) :
    1024*i.val+k.val < 262144 ∧ 262144 ≤ active a ∧ active a ≤ 2^Tail.variables a := by
  exact ⟨by omega,by unfold active;omega,(Sum.cube_room a).1⟩

theorem zBasis_total (a : Profile) (u : Array F) :
    (∑ j : Fin (2^Tail.variables a),
      cell u j.val • zBasis (corner (Tail.variables a) j.val)) = rawZ u := by
  funext i k
  have wide : 10 ≤ Tail.variables a := by cases a <;> decide +kernel
  obtain ⟨small,lower,room⟩ := z_address a i k
  have fit : i.val*1024+k.val < 2^Tail.variables a := by
    rw [Nat.mul_comm i.val]
    exact small.trans_le (lower.trans room)
  let z : Fin (2^Tail.variables a) := ⟨i.val*1024+k.val,fit⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zBasis]
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rw [Product.Fold.limbWeight_corner wide z.isLt k fit,ite_eq_left rfl,mul_one,
      rawZ,Nat.mul_comm 1024]
  · intro j _ ne
    rw [Product.Fold.limbWeight_corner wide j.isLt k fit,
      ite_eq_right (fun eq => ne (Fin.ext eq)),mul_zero]

theorem response_total (r : Row) (h : Header) (s u : Array F) :
    total h.a u (zWeight (selectRow r) h s) =
      responseMap s 256 (fun i => (eqTable ((h.prev.point.drop 8).take 8))[i]!)
        (eqTable (h.prev.point.take 2)) r (rawZ u) := by
  rw [← zBasis_total h.a u]
  simp only [total,zWeight_at,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Cryptix.CertiAkita.Direct.Tail.Rows
