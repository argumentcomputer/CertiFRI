import CryptixProofs.CertiAkita.DirectTailMixedProject
import CryptixProofs.CertiAkita.DirectTailRows

/-!
# A linear functional on the tail panel for each batch row

The two path blocks contribute nothing here. The direct row applies
the trace basis and the remaining rows subtract the corresponding
signed convolutions. Both families of planes occupy the same grid.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (Grid grid eqTable powers scalar rotate sum scale)
open Product (bank slices sum_model)
open Product.Fold

def mixWeight (w : ℕ → L) (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid) :=
  projected w (by decide : 4*256 ≤ 1024) (blocks h.a) (1024+16*blocks h.a) 1024
    (basisWeights h.prev) (eqTable (h.prev.point.drop 16))
    (powers (scalar 65536) 8) (powers (scalar 16) 32) ch g.lo g.hi

theorem pick_mix (w : ℕ → L) (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid) :
    Pick w 0 (fun a => mix h ch (bank a) g) (mixWeight w h ch g) :=
  pick_projected w (by decide) (le_refl 1024) (le_refl 256) (blocks h.a)
    (1024+16*blocks h.a) 1024 (basisWeights h.prev) (eqTable (h.prev.point.drop 16))
    (powers (scalar 65536) 8) (powers (scalar 16) 32) ch g.lo g.hi

def mixAction (h : Header) (ch : ℕ → QuadShell.Challenge) : Row → Panel →ₗ[L] L
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) =>
      applyPoint (blocks h.a) 8 1024 (basisWeights h.prev)
        (eqTable (h.prev.point.drop 16)) (powers (scalar 65536) 8)
  | .inr (.inr (.inr (.inl i))) =>
      -signedImageAction (blocks h.a) 32 (1024+16*blocks h.a) (powers (scalar 16) 32) ch i
  | .inr (.inr (.inr (.inr j))) =>
      -carrierAction (blocks h.a) 8 1024 (powers (scalar 65536) 8) ch j

theorem mix_outside (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid)
    {i : ℕ} (out : i < 608) : mixWeight (spike i) h ch g = 0 := by
  unfold mixWeight
  exact projected_zero _ _ _ _ _ _ _ _ _ _ _ out

theorem mix_direct (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid) :
    mixWeight (spike 608) h ch g =
      applyPoint (blocks h.a) 8 1024 (basisWeights h.prev)
        (eqTable (h.prev.point.drop 16)) (powers (scalar 65536) 8) (panel g) := by
  rw [apply_grid,mixWeight,projected_direct]

theorem mix_image (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid) (i : Fin 1024) :
    mixWeight (spike (609+i.val)) h ch g =
      -signedImageAction (blocks h.a) 32 (1024+16*blocks h.a)
        (powers (scalar 16) 32) ch i (panel g) := by
  rw [signedImageAction_grid,mixWeight,projected_image _ _ _ _ _ _ _ _ _ _ _ (le_refl 1024)]

theorem mix_carrier (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid) (j : Fin 256) :
    mixWeight (spike (1633+j.val)) h ch g =
      -carrierAction (blocks h.a) 8 1024 (powers (scalar 65536) 8) ch j (panel g) := by
  rw [carrierRows_grid,mixWeight,projected_carrier _ _ _ _ _ _ _ _ _ _ _ (le_refl 1024)]

theorem mix_grid (r : Row) (h : Header) (ch : ℕ → QuadShell.Challenge) (g : Grid) :
    mixWeight (selectRow r) h ch g = mixAction h ch r (panel g) := by
  rcases r with i|i|i|i|i
  · rw [selectRow,first_order]
    exact mix_outside h ch g (by omega)
  · rw [selectRow,second_order]
    exact mix_outside h ch g (by omega)
  · rw [selectRow,evaluation_order]
    exact mix_direct h ch g
  · rw [selectRow,image_order]
    exact mix_image h ch g i
  · rw [selectRow,contraction_order]
    exact mix_carrier h ch g i

end Cryptix.CertiAkita.Direct.Tail.Rows
