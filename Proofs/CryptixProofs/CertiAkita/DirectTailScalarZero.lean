import CryptixProofs.CertiAkita.DirectTailScalarAction

/-!
# Whole-block and radix-plane zero padding in the registry

A zero source block has zero setup image. The balanced radix-16
digits of this zero image are themselves zero. Both the live
and full image arrays therefore give identical zero-default reads
at every index, including beyond either array.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open QuadField (p scalar)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (planes outer)
open DigitCheck (shape)
open Product.Fold (carrierCells carrierFold signedAction)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)

theorem registry_count (a : Profile) :
    ExtractRegistry.blocks (shape .second a) = paddedBlocks a := by
  cases a <;> decide +kernel

theorem registry_room (a : Profile) :
    blocks a ≤ ExtractRegistry.blocks (shape .second a) := by
  rw [registry_count]
  exact (blocks_room a).2.1

theorem liveBlock_zero (a : Profile) (v : Array F) (size : v.size = Second.active a)
    {b : ℕ} (after : blocks a ≤ b) (i : Fin 256) (k : Fin 1024) :
    liveBlock v b i k = 0 := by
  have fit := blocks_room a
  have past : v.size ≤ (b*256+i.val)*1024+k.val := by omega
  rw [liveBlock,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none past,Option.getD_none]

theorem blockProduct_zero (a : Profile) (s v : Array F) (size : v.size = Second.active a)
    {b : ℕ} (after : blocks a ≤ b) (j : Fin 1024) : blockProduct s v b j = 0 := by
  apply QuadField.scalar_injective
  rw [blockProduct,QuadMatrixCommit.action_field,QuadField.scalar_zero]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  unfold convolutionTerm
  split <;> simp only [lift,liveBlock_zero a v size after,QuadField.scalar_zero,zero_mul,neg_zero]

theorem image_zero (a : Profile) (s v : Array F) (size : v.size = Second.active a)
    {r : ℕ} (after : blocks a*1024 ≤ r) :
    (ExtractRegistry.images (shape .second a) s v).getD r 0 = 0 := by
  let n := ExtractRegistry.blocks (shape .second a)
  by_cases pos : r < n*1024
  · let b : Fin n := ⟨r/1024,by omega⟩
    let k : Fin 1024 := ⟨r%1024,by omega⟩
    have idx : b.val*1024+k.val = r := by dsimp [b,k];omega
    have late : blocks a ≤ b.val := by dsimp [b];omega
    rw [← idx,registry_product,blockProduct_zero a s v size late]
  · have len : (ExtractRegistry.images (shape .second a) s v).size = n*1024 :=
      Vector.size_toArray _
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]

theorem images_get (a : Profile) (s v : Array F) (size : v.size = Second.active a) (r : ℕ) :
    (ExtractRegistry.images (shape .second a) s v).getD r 0 = (liveImages a s v).getD r 0 := by
  by_cases pos : r < blocks a*1024
  · let b : Fin (blocks a) := ⟨r/1024,by omega⟩
    let k : Fin 1024 := ⟨r%1024,by omega⟩
    have idx : b.val*1024+k.val = r := by dsimp [b,k];omega
    rw [← idx,liveImages_at]
    exact registry_product a s v (b.castLE (registry_room a)) k
  · rw [image_zero a s v size (by omega),Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [liveImages_size];omega),Option.getD_none]

end Cryptix.CertiAkita.Direct.Tail
