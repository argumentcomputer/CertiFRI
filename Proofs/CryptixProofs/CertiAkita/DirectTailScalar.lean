import CryptixProofs.CertiAkita.DirectTailScalarWeights
import CryptixProofs.CertiAkita.DirectProductRows

/-!
# Recovering the packed trace value from the live partials

The original packed multilinear evaluation is exactly the sum on the
retained blocks. This includes the zero suffix inside the last live
block and all entirely omitted blocks. The identity uses the point
length and the source array length, with no condition on its values.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open Reduction.Projection (eqTable)
open Product (cell)

def partialWeight (c : Claim) (pos : Fin 256) (low : Fin 4) :=
  QuadCube.basis ((c.point.map model).take 2) low.val *
  QuadCube.basis (((c.point.map model).drop 8).take 8) pos.val

def partials (v : Array F) (c : Claim) (b : ℕ) (j : Fin 256) :=
  ∑ pos : Fin 256, ∑ low : Fin 4,
    partialWeight c pos low * cell v (sourceIndex b j pos low)

def blockTotal (c : Claim) (e : ℕ → Fin 256 → L) (b : ℕ) :=
  ∑ j : Fin 256,
    model (eqTable (c.point.drop 16))[b]! * model (basisWeights c)[j.val]! * e b j

def reconstruct (a : Profile) (c : Claim) (e : ℕ → Fin 256 → L) :=
  ∑ b : Fin (blocks a), blockTotal c e b.val

theorem cell_zero (a : Profile) (v : Array F) (size : v.size = Second.active a)
    (b : ℕ) (j pos : Fin 256) (low : Fin 4)
    (out : blocks a ≤ b ∨ (b+1 = blocks a ∧ 72 ≤ pos.val)) :
    cell v (sourceIndex b j pos low) = 0 := by
  have far : v.size ≤ sourceIndex b j pos low := by
    rw [size,← not_lt,slot_live]
    omega
  rw [cell,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none far,Option.getD_none,
    QuadField.scalar_zero,map_zero]

theorem partials_zero (a : Profile) (v : Array F) (c : Claim) (size : v.size = Second.active a)
    {b : ℕ} (out : blocks a ≤ b) (j : Fin 256) : partials v c b j = 0 := by
  refine Finset.sum_eq_zero fun pos _ => Finset.sum_eq_zero fun low _ => ?_
  rw [cell_zero a _ size _ _ _ _ (.inl out),mul_zero]

theorem trim_blocks (a : Profile) (v : Array F) (c : Claim) (size : v.size = Second.active a) :
    (∑ b : Fin (paddedBlocks a), blockTotal c (partials v c) b.val) =
      reconstruct a c (partials v c) := by
  rw [reconstruct,Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  have trim : (∑ b ∈ Finset.range (paddedBlocks a - blocks a),
      blockTotal c (partials v c) (blocks a + b)) = 0 := by
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_
    rw [partials_zero a _ c size (by omega),mul_zero]
  rw [← Nat.add_sub_of_le (blocks_room a).2.1,Finset.sum_range_add,trim,add_zero]

private theorem collect (a b c d q t : L) :
    a * (b * (c * d)) * (q * t) = d * (b * q) * (a * c * t) := by ring

theorem packed_full (a : Profile) (v : Array F) (c : Claim)
    (len : c.point.length = pointSize a) :
    TraceLine.packed v c.point c.sel =
      ∑ b : Fin (paddedBlocks a), blockTotal c (partials v c) b.val := by
  have wide : 16 ≤ c.point.length := len.symm ▸ (blocks_room a).2.2.1
  have volume : 2^c.point.length = paddedBlocks a * 65536 := by
    rw [len,(blocks_room a).2.2.2.1]
  let f := fun (i : ℕ) (q : Fin 4) =>
    QuadCube.basis (c.point.map model) i * (model (quarter c.sel q.val) *
      model (QuadField.embed (TraceLine.raw v i q)))
  rw [TraceLine.packed,volume]
  simp only [quarter_eq,Finset.mul_sum]
  rw [scalar_sum _ f]
  simp only [blockTotal,partials,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun low _ => ?_
  dsimp only [f,partialWeight]
  rw [packed_basis _ (by rw [List.length_map];exact wide),TraceLine.raw,source_address,
    basisWeights_at c wide,block_weight a c len _ b.isLt,QuadField.model_embed,cell]
  exact collect _ _ _ _ _ _

theorem packed_eq (a : Profile) (v : Array F) (c : Claim)
    (len : c.point.length = pointSize a) (size : v.size = Second.active a) :
    TraceLine.packed v c.point c.sel = reconstruct a c (partials v c) :=
  (packed_full a v c len).trans (trim_blocks a v c size)

theorem correct_iff (a : Profile) (v : Array F) (c : Claim)
    (len : c.point.length = pointSize a) (size : v.size = Second.active a) :
    TraceLine.Correct v c ↔ model c.value = reconstruct a c (partials v c) := by
  rw [TraceLine.Correct,packed_eq a v c len size]

end Cryptix.CertiAkita.Direct.Tail
