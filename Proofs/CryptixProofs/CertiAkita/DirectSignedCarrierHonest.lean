import CryptixProofs.CertiAkita.DirectSignedCarrierDigits

/-!
# Honest carrier equations for both signed folds

The contraction of the recomposed source response uses the low
two coordinates and the source position bits in the opening request.
The next response uses the ten position bits of the previous point.
The block sums below therefore act on the true input partials.
Only the point lengths are required, even for arbitrary lanes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

open QuadTrace (convolution convolutionTerm)
open QuadPartial (liftCarrier)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape shape)

open QuadPartial (iota)

theorem honestContract₁_ch (h : Header) (cells : Array F)
    (ch : Fin h.x.profile.width → Fin 256 → K)
    (len : h.q.point.length = h.x.profile.nv) (j : Fin 256) :
    responseContract₁ h (fun i k => algebraMap K L
      (∑ b, convolution (iota (ch b)) (QuadProduct.lift (QuadMatrixCommit.digits cells
        1024 h.x.profile.width (b.val*h.x.profile.width) i)) k)) j =
      ∑ b, convolution (liftCarrier (ch b))
        (MLE.planes h.x.profile cells (h.q.point.map model) b) j := by
  obtain ⟨nv,width⟩ := MLE.dimensions h.x.profile
  have room : 10+h.x.profile.width.log2 ≤ h.q.point.length := by omega
  dsimp only [responseContract₁]
  rw [carrierContract_digits,carrierRecompose_fold,carrierContract_basis _ _ room width]
  exact carrierContract_fold h.x.profile.width cells ch (h.q.point.map model)
    h.x.profile.width.log2 j

theorem honestContract₂_ch (h : Second.Header) (u : Array F)
    (ch : Fin (Second.blocks h.a) → Fin 256 → K)
    (len : h.previous.point.length = Reduction.axes h.a) (j : Fin 256) :
    responseContract₂ h (fun i k => algebraMap K L (carrierFold 1024 u ch i k)) j =
      ∑ b, convolution (liftCarrier (ch b))
        (previousPlanes h.a u (h.previous.point.map model) b) j := by
  have room : 10+10 ≤ h.previous.point.length := by
    rw [len]
    cases h.a <;> decide +kernel
  dsimp only [responseContract₂]
  rw [carrierContract_basis _ _ room (show 2^10 = 1024 by rfl)]
  exact carrierContract_fold 1024 u ch (h.previous.point.map model) 10 j

theorem honestContract₁ (h : Header) (cells : Array F)
    (len : h.q.point.length = h.x.profile.nv) (j : Fin 256) :
    responseContract₁ h (fun i k => algebraMap K L (honest₁ h cells i k)) j =
      ∑ b : Fin h.x.profile.width, convolution (liftCarrier (challenges₁ h b))
        (MLE.planes h.x.profile cells (h.q.point.map model) b) j :=
  honestContract₁_ch h cells (challenges₁ h) len j

theorem honestContract₂ (h : Second.Header) (u : Array F)
    (len : h.previous.point.length = Reduction.axes h.a) (j : Fin 256) :
    responseContract₂ h (fun i k => algebraMap K L (honest₂ h u i k)) j =
      ∑ b : Fin (Second.blocks h.a), convolution (liftCarrier (challenges₂ h b))
        (previousPlanes h.a u (h.previous.point.map model) b) j :=
  honestContract₂_ch h u (challenges₂ h) len j

end Cryptix.CertiAkita.Direct.Product.Fold
