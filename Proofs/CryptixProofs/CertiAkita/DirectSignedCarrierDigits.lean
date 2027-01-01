import CryptixProofs.CertiAkita.DirectSignedCarrierMix

/-!
# Recombining the eight signed radix planes

The first executable contract weights each source slot by its
radix power. Reindexing by position and digit makes this the
embedded contraction of the recomposed response. The identity is
valid also for zero-padded positions outside the live prefix.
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

open QuadMatrixCommit (slot slots digits_recompose)
open QuadPartial (iota coefficient carrier_mul convolution_sum weighted_convolution)
open QuadCube (basis)

def carrierRecompose {m : ℕ} (z : Fin (8*m) → Fin 1024 → K) (p : Fin m) (k : Fin 1024) :=
  ∑ i : Fin 8, (65536 : K)^i.val * z (slot p i) k

theorem carrierRecompose_fold (m : ℕ) {n : ℕ} (cells : Array F) (ch : Fin n → Fin 256 → K) :
    carrierRecompose (m := m) (fun i k => ∑ b, convolution (iota (ch b))
      (QuadProduct.lift (QuadMatrixCommit.digits cells 1024 m (b.val*m) i)) k) =
      carrierFold m cells ch := by
  funext p k
  simp only [carrierRecompose,Finset.mul_sum]
  rw [Finset.sum_comm,carrierFold]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← QuadPartial.sum_scaled_right (iota (ch b))
    (fun i : Fin 8 => QuadProduct.lift (QuadMatrixCommit.digits cells 1024 m (b.val*m) (slot p i)))
    (fun i => (65536 : K)^i.val)]
  have e : (fun r : Fin 1024 => ∑ i : Fin 8, (65536 : K)^i.val *
      QuadProduct.lift (QuadMatrixCommit.digits cells 1024 m (b.val*m) (slot p i)) r) =
      carrierCells m cells b.val p := by
    funext r
    exact digits_recompose cells (b.val*m) p r
  rw [e]

private theorem radix_power (i : Fin 8) :
    model (powers (scalar 65536) 8)[i.val]! = algebraMap K L ((65536 : K)^i.val) := by
  rw [power_at _ i.isLt,scalar,QuadField.model_embed,QuadField.scalar_nat,
    Nat.cast_ofNat,map_pow]

theorem carrierContract_digits {m : ℕ} (pos source : Array E)
    (z : Fin (8*m) → Fin 1024 → K) (j : Fin 256) :
    responseContract (fun i => pos[i/8]! * (powers (scalar 65536) 8)[i%8]!)
      source (fun i k => algebraMap K L (z i k)) j =
    responseContract (fun i => pos[i]!) source
      (fun i k => algebraMap K L (carrierRecompose z i k)) j := by
  unfold responseContract
  rw [← Equiv.sum_comp (slots m),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [carrierRecompose,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have sl : slots m (p,i) = slot p i := rfl
  have col : (slots m (p,i)).val / 8 = p.val := by rw [sl]; dsimp [slot]; omega
  have rem : (slots m (p,i)).val % 8 = i.val := by rw [sl]; dsimp [slot]; omega
  rw [col,rem,QuadField.model_mul,radix_power,map_mul]
  simp only [sl,mul_assoc]

end Cryptix.CertiAkita.Direct.Product.Fold
