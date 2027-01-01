import CryptixProofs.CertiAkita.DirectTailPathValue
import CryptixProofs.CertiAkita.DirectTailGrid

/-!
# Reading the 73,728 unexpanded tail cells

A grid coordinate of the packed tail reads one scalar. The selectors
therefore use the actual suffix offset without the four-to-one lane
expansion of the earlier commitments.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (F L model)
open Product (cell corner corner_model corner_size grid_at)
open Product.Fold (binary binaryAt binaryLevel)
open QuadSuccessor.Radix16.RangeSum (basis_bits)

theorem bit_total (a : Profile) (u : Array F) {j : ℕ} (hj : j < 73728) :
    total a u (fun xs => model (bits a xs j)) = cell u (offset a+j) := by
  have room : offset a+73728 ≤ 2^Tail.variables a := (Sum.cube_room a).1
  have wide : 8 ≤ Tail.variables a := by cases a <;> decide
  have entry (i : Fin (2^Tail.variables a)) :
      model (bits a (corner (Tail.variables a) i.val) j) =
        if i.val = offset a+j then 1 else 0 := by
    rw [bits,grid_at _ (by rw [corner_size];omega) (by rw [corner_size];omega),
      corner_model,basis_bits _ _ _ i.isLt (by omega)]
  let k : Fin (2^Tail.variables a) := ⟨offset a+j,by omega⟩
  simp only [total,entry]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [ite_eq_left (show k.val = offset a+j by rfl),one_mul]
  · intro i _ ne
    rw [ite_eq_right (fun eq => ne (Fin.ext eq)),zero_mul]

private theorem level_total (w : ℕ → L) (a : Profile) (s u : Array F) (d count off : ℕ)
    (fit : off+count*d+count*d ≤ 73728) :
    total a u (fun xs => binaryLevel w s d count off (fun j => model (bits a xs j))) =
      binaryLevel w s d count off (fun j => cell u (offset a+j)) := by
  unfold total binaryLevel
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have block := Nat.mul_le_mul_left d i.isLt
  rw [Nat.mul_succ,Nat.mul_comm d count] at block
  have lo : off+(d*i.val+j.val) < 73728 := by omega
  have hi : off+count*d+(d*i.val+j.val) < 73728 := by omega
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← bit_total a u lo,← bit_total a u hi]
  rfl

theorem binary_total (w : ℕ → L) (a : Profile) (s u : Array F) :
    total a u (fun xs => binary w s (bits a xs)) =
      binaryAt w s (fun j => cell u (offset a+j)) := by
  unfold binary binaryAt
  rw [total_add,level_total _ _ _ _ 32 1024 0 (by decide),
    level_total _ _ _ _ 16 256 65536 (by decide)]

end Cryptix.CertiAkita.Direct.Tail.Rows
