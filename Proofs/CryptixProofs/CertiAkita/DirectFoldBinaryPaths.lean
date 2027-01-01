import CryptixProofs.CertiAkita.DirectFoldBinaryParts

/-!
# Both 304-row binary paths of the direct fold

In each path the initial rows decode 256 scalars. The next 32
subtract the first matrix image from the next decoded scalars.
The last 16 return the second matrix image. Each path reads its
own pair of physical blocks using the same setup.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (F L)
open QuadSuccessor.Radix16.Fusion (PathIndex pathOrder)

def binaryPath (setup : Array F) (first second : ℕ) (chi : ℕ → L) : PathIndex → L :=
  Sum.elim (binaryDecode first chi) (Sum.elim
    (fun r => binaryDecode second chi r - binaryAction setup 1024 first chi r)
    (binaryAction setup 256 second chi))

theorem binary_parts (w : ℕ → L) (setup : Array F) (o first second : ℕ) (chi : ℕ → L) :
    binaryPart w setup o 32 1024 first chi + binaryPart w setup o 16 256 second chi =
      ∑ j : PathIndex, w (o+(pathOrder j).val) * binaryPath setup first second chi j := by
  have initial (i : Fin 256) : (pathOrder (.inl i)).val = i.val := rfl
  rw [binaryPart₁,binaryPart₂,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [binaryPath,Sum.elim_inl,Sum.elim_inr,initial,compression_order,payload_order,
    ← Nat.add_assoc o,mul_sub,Finset.sum_sub_distrib]
  abel

theorem binary_level_parts (w : ℕ → L) (setup : Array F) (d count off : ℕ) (chi : ℕ → L) :
    binaryLevel w setup d count off chi =
      binaryPart w setup 0 d count off chi + binaryPart w setup 304 d count (off+count*d) chi := by
  simp only [binaryLevel,binaryPart,Finset.sum_add_distrib]

theorem binary_paths (w : ℕ → L) (setup : Array F) (chi : ℕ → L) :
    binaryAt w setup chi =
      (∑ j : PathIndex, w (pathOrder j).val * binaryPath setup 0 65536 chi j) +
      ∑ j : PathIndex, w (304+(pathOrder j).val) * binaryPath setup 32768 69632 chi j := by
  rw [binaryAt,binary_level_parts,binary_level_parts,add_add_add_comm,
    binary_parts,binary_parts]
  simp only [Nat.zero_add]

theorem binaryAt_first (j : PathIndex) (setup : Array F) (chi : ℕ → L) :
    binaryAt (spike (pathOrder j).val) setup chi = binaryPath setup 0 65536 chi j := by
  have skip (i : PathIndex) : spike (pathOrder j).val (304+(pathOrder i).val) = 0 :=
    ite_eq_right (by omega)
  rw [binary_paths]
  simp only [skip,zero_mul,Finset.sum_const_zero,add_zero]
  simp [spike,Fin.val_inj,pathOrder.injective.eq_iff]

theorem binaryAt_second (j : PathIndex) (setup : Array F) (chi : ℕ → L) :
    binaryAt (spike (304+(pathOrder j).val)) setup chi = binaryPath setup 32768 69632 chi j := by
  have skip (i : PathIndex) : spike (304+(pathOrder j).val) (pathOrder i).val = 0 :=
    ite_eq_right (by omega)
  rw [binary_paths]
  simp only [skip,zero_mul,Finset.sum_const_zero,zero_add]
  simp [spike,Fin.val_inj,pathOrder.injective.eq_iff]

end Cryptix.CertiAkita.Direct.Product.Fold
