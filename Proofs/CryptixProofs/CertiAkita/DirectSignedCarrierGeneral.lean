import CryptixProofs.CertiAkita.DirectSignedCarrierGrid
import CryptixProofs.CertiAkita.DirectFoldResponseSplit

/-!
# Signed carrier identities before choosing lanes

Both projections are linear in the digit panel. The first includes
the affine translation by 2184, while the second uses the cells as
stored. Each family of lanes is kept arbitrary throughout.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

open QuadTrace (convolution convolutionTerm)
open QuadPartial (liftCarrier)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape shape)

theorem carrierAction_compact (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 256) (t : Shape) (h : Header) (u : Array F) :
    imageTotal₁ t h u (fun g => carrierRows count digits start radix ch g.lo g.hi j) =
      carrierAction count digits start radix ch j (compactPanel t h.x.profile u) := by
  simp only [compactPanel,map_add,map_sum,map_smul,smul_eq_mul,carrierRows_grid,imageTotal₁,against]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

theorem carrierAction_plain (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 256) (t : Shape) (u : Array F) :
    imageTotal₂ t u (fun g => carrierRows count digits start radix ch g.lo g.hi j) =
      carrierAction count digits start radix ch j (plainPanel t u) := by
  simp only [plainPanel,map_sum,map_smul,smul_eq_mul,carrierRows_grid,imageTotal₂,against]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem carrierTotal₁_ch (h : Header) (u : Array F) (ch : ℕ → QuadShell.Challenge) (j : Fin 256) :
    imageTotal₁ (shape .first h.x.profile) h u (fun g =>
      carrierRows h.x.profile.width 8 (96*h.x.profile.width) (powers (scalar 65536) 8)
        ch g.lo g.hi j) =
      ∑ b : Fin h.x.profile.width, convolution
        (liftCarrier (fun k => QuadField.scalar (ch b.val)[k.val]!)) (decoded₁ h.x.profile u b) j := by
  rw [carrierAction_compact,carrierAction_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [funext (decoded₁_exact h.x.profile u b)]

theorem carrierTotal₂_ch (h : Second.Header) (u : Array F) (ch : ℕ → QuadShell.Challenge)
    (j : Fin 256) :
    imageTotal₂ (shape .second h.a) u (fun g =>
      carrierRows (Second.blocks h.a) 32 (5*1024*4) (powers (scalar 16) 32) ch g.lo g.hi j) =
      ∑ b : Fin (Second.blocks h.a), convolution
        (liftCarrier (fun k => QuadField.scalar (ch b.val)[k.val]!)) (decoded₂ h.a u b) j := by
  rw [carrierAction_plain,carrierAction_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [funext (decoded₂_exact h.a u b)]

theorem carrierLift_get (v : QuadShell.Challenge) :
    (fun k : Fin 256 => QuadField.scalar v[k.val]!) = QuadProduct.lift v.get := by
  funext k
  rw [getElem!_pos v k.val k.isLt]
  rfl

theorem carrierLane_map (count : ℕ) (ch : ℕ → QuadShell.Challenge) (b : Fin count) :
    ((Array.range count).map ch)[b.val]! = ch b.val := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_map,Array.getElem_range]

end Cryptix.CertiAkita.Direct.Product.Fold
