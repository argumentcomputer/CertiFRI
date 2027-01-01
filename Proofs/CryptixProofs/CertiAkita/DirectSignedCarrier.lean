import CryptixProofs.CertiAkita.DirectSignedCarrierGeneral
import CryptixProofs.CertiAkita.DirectSignedHonest
import CryptixProofs.CertiAkita.DirectFoldResponseEquations

/-!
# Signed carrier rows from the two executable headers

The first header caches the lane array, whereas the second derives
each lane directly at its block index. The two resulting identities
use the same challenges as the corresponding honest responses.
They assume the matrix equations on a single registered array.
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

theorem carrierTotal₁ (h : Header) (u : Array F) (j : Fin 256) :
    imageTotal₁ (shape .first h.x.profile) h u (fun g => carrierRows₁ h g j) =
      ∑ b : Fin h.x.profile.width, convolution (liftCarrier (challenges₁ h b))
        (decoded₁ h.x.profile u b) j := by
  unfold carrierRows₁
  rw [carrierTotal₁_ch]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [carrierLane_map,carrierLift_get,challenges₁]

theorem carrierTotal₂ (h : Second.Header) (u : Array F) (j : Fin 256) :
    imageTotal₂ (shape .second h.a) u (fun g => carrierRows₂ h g j) =
      ∑ b : Fin (Second.blocks h.a), convolution (liftCarrier (challenges₂ h b))
        (decoded₂ h.a u b) j := by
  unfold carrierRows₂
  rw [carrierTotal₂_ch]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [carrierLift_get,challenges₂]

theorem response_carrier₁ (h : Header) (c : Claims) (s u : Array F)
    (ok : (Instance.source h c s).MatrixHolds u) (j : Fin 256) :
    responseContract₁ h (totalZ₁ (shape .first h.x.profile) h u) j =
      ∑ b : Fin h.x.profile.width, convolution (liftCarrier (challenges₁ h b))
        (decoded₁ h.x.profile u b) j :=
  ((response_equations₁ h c s u ok).2 j).trans (carrierTotal₁ h u j)

theorem response_carrier₂ (h : Second.Header) (c : Claims) (s u : Array F)
    (ok : (Instance.carried h c s).MatrixHolds u) (j : Fin 256) :
    responseContract₂ h (totalZ₂ (shape .second h.a) u) j =
      ∑ b : Fin (Second.blocks h.a), convolution (liftCarrier (challenges₂ h b))
        (decoded₂ h.a u b) j :=
  ((response_equations₂ h c s u ok).2 j).trans (carrierTotal₂ h u j)

end Cryptix.CertiAkita.Direct.Product.Fold
