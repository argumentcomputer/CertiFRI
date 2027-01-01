import CryptixProofs.CertiAkita.DirectFoldBinaryCells
import CryptixProofs.CertiAkita.DirectFoldTarget

/-!
# Reading a complete binary path from 304 direct equations

A main image supplies the 256 input scalars. Both short compression
equations live in the base field, and the final action returns the
claimed 16-coefficient public image. The range predicate suffices for
both blocks in both paths without requiring canonical expansions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (F K L scalar)
open QuadSuccessor (load decodeBits Columns Each negativeBit)
open QuadSuccessor.Radix16.Fusion (PathIndex)
open DigitCheck (Shape)

structure BinaryEquations (s : Shape) (u setup : Array F) (first second : ℕ)
    (img : Image) (action : Fin 256 → L) : Prop where
  decoded : ∀ j : Fin 256, algebraMap K L (decodeBits (by decide : 1024*32 = 128*256)
    (load u (4*s.rows+first)) j) = action j
  compressed : ∀ j : Fin 32, decodeBits (by decide : 256*16 = 128*32)
    (load u (4*s.rows+second)) j = scalar (Poly.action (QuadCompress.matrix setup 32 1024)
      (load u (4*s.rows+first)) 0 j)
  payload : ∀ j : Fin 16, Poly.action (QuadCompress.matrix setup 16 256)
    (load u (4*s.rows+second)) 0 j = img.get j

theorem binaryCells_iff (s : Shape) (u setup : Array F) (first second : ℕ)
    (img : Image) (action : Fin 256 → L) :
    (∀ j : PathIndex, binaryCells s u setup first second j =
       wantPath img j + Sum.elim action (fun _ => 0) j) ↔
      BinaryEquations s u setup first second img action := by
  have read (j : Fin 16) : img[j.val]! = img.get j := by
    rw [getElem!_pos img j.val j.isLt]
    rfl
  simp only [Sum.forall,binaryCells,wantPath,Sum.elim_inl,Sum.elim_inr,zero_add,add_zero,
    map_eq_zero_iff _ (algebraMap K L).injective,sub_eq_zero,QuadField.model_embed,read,
    (algebraMap K L).injective.eq_iff,QuadField.scalar_injective.eq_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.decoded,h.compressed,h.payload⟩⟩

structure BinaryRanged (s : Shape) (u : Array F) (first second : ℕ) : Prop where
  left : Each negativeBit (load u (4*s.rows+first) : Columns 32 1024)
  right : Each negativeBit (load u (4*s.rows+second) : Columns 16 256)

theorem binary_range {s : Shape} {u : Array F} (ranged : DigitCheck.Ranged s u)
    {first second : ℕ} (left : first+32768 ≤ 73728) (right : second+4096 ≤ 73728) :
    BinaryRanged s u first second := by
  constructor
  · intro i k
    rw [load,Nat.add_assoc (4*s.rows),Nat.add_assoc (4*s.rows)]
    exact ranged.2 _ (by omega)
  · intro i k
    rw [load,Nat.add_assoc (4*s.rows),Nat.add_assoc (4*s.rows)]
    exact ranged.2 _ (by omega)

theorem binary_ranges {s : Shape} {u : Array F} (ranged : DigitCheck.Ranged s u) :
    BinaryRanged s u 0 65536 ∧ BinaryRanged s u 32768 69632 :=
  ⟨binary_range ranged (by decide) (by decide),binary_range ranged (by decide) (by decide)⟩

end Cryptix.CertiAkita.Direct.Product.Fold
