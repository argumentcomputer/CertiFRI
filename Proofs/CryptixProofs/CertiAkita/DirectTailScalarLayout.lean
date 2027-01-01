import CryptixProofs.CertiAkita.DirectTraceBinding
import CryptixProofs.CertiAkita.DirectMLE

/-!
# Reindexing packed trace coordinates by carrier coefficient

The packed coordinate has two residue bits, six low carrier bits,
eight position bits and the block index. The selector supplies the
two high carrier bits. Pairing a coordinate with a selector quarter
enumerates the original 1,024-coefficient blocks exactly once.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open QuadCube (basis)
open TraceLine (Claim Selector)

def packedIndex (b : ℕ) (j pos : Fin 256) (low : Fin 4) :=
  (b*256+pos.val)*256 + j.val%64*4 + low.val

def sourceIndex (b : ℕ) (j pos : Fin 256) (low : Fin 4) :=
  (b*256+pos.val)*1024 + (4*j.val+low.val)

def piece (j : Fin 256) : Fin 4 := ⟨j.val/64,by omega⟩

theorem source_address (b : ℕ) (j pos : Fin 256) (low : Fin 4) :
    TraceLine.address (packedIndex b j pos low) (piece j).val = sourceIndex b j pos low := by
  unfold TraceLine.address packedIndex sourceIndex piece
  dsimp only
  omega

theorem packed_range (b : ℕ) (j pos : Fin 256) (low : Fin 4) :
    b*65536 ≤ packedIndex b j pos low ∧ packedIndex b j pos low < (b+1)*65536 := by
  unfold packedIndex
  omega

theorem source_range (b : ℕ) (j pos : Fin 256) (low : Fin 4) :
    b*262144 ≤ sourceIndex b j pos low ∧ sourceIndex b j pos low < (b+1)*262144 := by
  unfold sourceIndex
  omega

abbrev ScalarAxes (n : ℕ) := Fin n × Fin 256 × Fin 256 × Fin 4

def scalarLayout (n : ℕ) : ScalarAxes n ≃ Fin (n*65536) × Fin 4 where
  toFun x :=
    (⟨packedIndex x.1.val x.2.1 x.2.2.1 x.2.2.2,
      (packed_range ..).2.trans_le (Nat.mul_le_mul_right _ x.1.isLt)⟩,piece x.2.1)
  invFun y :=
    (⟨y.1.val/65536,by omega⟩,⟨y.2.val*64+y.1.val/4%64,by omega⟩,
      ⟨y.1.val/256%256,by omega⟩,⟨y.1.val%4,by omega⟩)
  left_inv := by
    rintro ⟨b,j,pos,low⟩
    simp only [packedIndex,piece,Prod.mk.injEq,Fin.ext_iff]
    exact ⟨by omega,by omega,by omega,by omega⟩
  right_inv := by
    rintro ⟨k,q⟩
    simp only [packedIndex,piece,Prod.mk.injEq,Fin.ext_iff]
    exact ⟨by omega,by omega⟩

theorem scalar_sum (n : ℕ) (f : ℕ → Fin 4 → L) :
    (∑ i : Fin (n*65536), ∑ q : Fin 4, f i.val q) =
      ∑ b : Fin n, ∑ j : Fin 256, ∑ pos : Fin 256, ∑ low : Fin 4,
        f (packedIndex b.val j pos low) (piece j) := by
  have eq := Equiv.sum_comp (scalarLayout n)
    (fun y : Fin (n*65536) × Fin 4 => f y.1.val y.2)
  simp only [Fintype.sum_prod_type] at eq
  exact eq.symm

theorem packed_basis (xs : List L) (wide : 16 ≤ xs.length)
    (b : ℕ) (j pos : Fin 256) (low : Fin 4) :
    basis xs (packedIndex b j pos low) =
      basis (xs.take 2) low.val *
      (basis ((xs.drop 2).take 6) (j.val%64) *
      (basis ((xs.drop 8).take 8) pos.val * basis (xs.drop 16) b)) := by
  let i := packedIndex b j pos low
  have lower : i % 2^2 = low.val := by unfold i packedIndex;omega
  have mid : i / 2^2 % 2^6 = j.val%64 := by unfold i packedIndex;omega
  have high : i / 2^2 / 2^6 = b*256+pos.val := by unfold i packedIndex;omega
  have choice : (b*256+pos.val) % 2^8 = pos.val := by omega
  have index : (b*256+pos.val) / 2^8 = b := by omega
  have tail : (xs.drop 2).drop 6 = xs.drop 8 := List.drop_drop
  have top : (xs.drop 8).drop 8 = xs.drop 16 := List.drop_drop
  rw [MLE.basis_cut xs 2 (by omega),lower,
    MLE.basis_cut (xs.drop 2) 6 (by rw [List.length_drop];omega),mid,tail,high,
    MLE.basis_cut (xs.drop 8) 8 (by rw [List.length_drop];omega),top,choice,index]

end Cryptix.CertiAkita.Direct.Tail
