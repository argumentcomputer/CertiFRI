import CryptixProofs.CertiAkita.DirectSignedResponseConflict
import CryptixProofs.CertiAkita.DirectSignedImageCanonical

/-!
# Distribution of the physical signed response action

Applying the shared setup row after the fold is exactly folding
the individual predecessor products. No independence of challenge
coordinates or assumptions on the array contents are required.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape shape Ranged)
open QuadField (scalar p)
open QuadSuccessor (balanced sum3 span)

open QuadPartial (iota sum_left sum_right convolution_assoc)
open QuadTrace (convolution)
open QuadProduct (lift)

theorem signedAction_distributes {m n : ℕ} (s : Array F)
    (ch : Fin n → Fin 256 → K) (x : Fin n → Fin m → Fin 1024 → K) (j : Fin 1024) :
    signedAction s (fun i k => ∑ b, convolution (iota (ch b)) (x b i) k) j =
      ∑ b, convolution (iota (ch b)) (signedAction s (x b)) j := by
  unfold signedAction
  simp only [sum_left,convolution_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact (sum_right (iota (ch b)) (fun i => convolution (x b i)
    (lift (QuadCompress.matrix s 1024 m 0 i))) j).symm

theorem signedAction_inner (s cells : Array F) (width b : ℕ) :
    signedAction s (fun i => lift (QuadMatrixCommit.digits cells 1024 width (b*width) i)) =
      fun k => scalar (QuadMatrixCommit.inner s cells width b)[k.val] := by
  funext k
  rw [QuadMatrixCommit.inner,QuadMatrixCommit.row_eq,QuadMatrixCommit.action_field,
    QuadMatrixCommit.matrix_eq]
  rfl

theorem signedAction_carried (s u : Array F) (b : ℕ) :
    signedAction s (m:=1024)
      (fun i k => scalar (u.getD ((b*1024+i.val)*1024+k.val) 0)) =
      fun k => scalar (carriedProduct s u b k) := by
  funext k
  rw [carriedProduct,QuadMatrixCommit.action_field]
  rfl

theorem honestAction₁ (h : Header) (s cells : Array F) (j : Fin 1024) :
    signedAction s (honest₁ h cells) j =
      ∑ b : Fin h.x.profile.width, convolution (iota (challenges₁ h b))
        (fun k => scalar (QuadMatrixCommit.inner s cells h.x.profile.width b.val)[k.val]) j := by
  unfold honest₁
  rw [signedAction_distributes]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [signedAction_inner]

theorem honestAction₂ (h : Second.Header) (s u : Array F) (j : Fin 1024) :
    signedAction s (honest₂ h u) j =
      ∑ b : Fin (Second.blocks h.a), convolution (iota (challenges₂ h b))
        (fun k => scalar (carriedProduct s u b.val k)) j := by
  unfold honest₂
  rw [signedAction_distributes]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [signedAction_carried]

end Cryptix.CertiAkita.Direct.Product.Fold
