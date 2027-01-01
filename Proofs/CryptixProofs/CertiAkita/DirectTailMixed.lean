import CryptixProofs.CertiAkita.DirectTailMixedWeights
import CryptixProofs.CertiAkita.DirectTailGrid

/-!
# Recovering all mixed-radix rows on the observed column

The partial and image planes end before the first binary path.
Every read from the weighted grid is therefore an actual cell of
the padded cube. This yields the trace reconstruction and both
signed convolutions on the same decoded physical column.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (Grid grid eqTable powers scalar rotate sum scale)
open Product (bank slices sum_model)
open Product.Fold

private theorem mixed_cell (a : Profile) (u : Array F) (r : ℕ) (j : Fin 256)
    (live : r < 1024+144*blocks a) :
    weightedGrid a u r j = Product.cell u (r*256+j.val) := by
  apply grid_cell
  refine lt_of_lt_of_le ?_ (Tail.Sum.cube_room a).1
  unfold active
  omega

theorem mixedE_grid (a : Profile) (u : Array F) (b : Fin (blocks a)) :
    unpack 8 1024 (powers (scalar 65536) 8) (weightedGrid a u) b.val = decodedE u b.val := by
  funext j
  rw [decodedE]
  apply unpack_agrees
  intro r live
  exact mixed_cell a u r j (by omega)

theorem mixedT_grid (a : Profile) (u : Array F) (b : Fin (blocks a)) :
    assembleT 32 (1024+16*blocks a) (powers (scalar 16) 32)
      b.val (weightedGrid a u) = decodedT a u b.val := by
  funext j
  rw [decodedT,assembleT_apply,assembleT_apply]
  apply component_agrees
  intro r _ live
  exact mixed_cell a u r (imageWithin j) (by omega)

theorem mixed_action (r : Row) (h : Header) (ch : ℕ → QuadShell.Challenge) (u : Array F) :
    mixAction h ch r (weightedGrid h.a u) = mixed h ch u r := by
  rcases r with i|i|i|i|i
  · rfl
  · rfl
  · simp only [mixAction,mixed,applyPoint,LinearMap.coe_mk,AddHom.coe_mk,reconstruct,
      blockTotal,mixedE_grid]
  · simp only [mixAction,mixed,LinearMap.neg_apply,signedImageAction_apply,mixedT_grid]
  · simp only [mixAction,mixed,LinearMap.neg_apply,carrierAction_apply,mixedE_grid,
      carrierLift_get,laneValues]

theorem mix_total (r : Row) (h : Header) (ch : ℕ → QuadShell.Challenge) (u : Array F) :
    total h.a u (fun xs => mixWeight (selectRow r) h ch (grid xs)) = mixed h ch u r := by
  simp only [mix_grid]
  rw [grid_total,mixed_action]

end Cryptix.CertiAkita.Direct.Tail.Rows
