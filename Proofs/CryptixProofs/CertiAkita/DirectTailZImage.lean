import CryptixProofs.CertiAkita.DirectTailZ
import CryptixProofs.CertiAkita.DirectPairReportRows
import CryptixProofs.CertiAkita.DirectSignedImageBase

/-!
# Physical images of both tail response vectors

The public setup acts on two base-field columns. Lifting an image
after the action gives its public quadratic-field projection.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable sum)
open Product (bank cell corner)
open Product.Fold (Pick Row selectRow responseRow responseZ responseMap response_at
  ResponseTensor limbWeight)

open QuadField (scalar)
open QuadSuccessor (Columns)
open Product.Fold (responseImage responseImage_base signedColumns signedAction signedColumns_action
  imageLift)
open Product.Physical.Pair (SharedRow)
open ExtractRegistry (Bounded)
open QuadTrace (convolution)

def storedZ (u : Array F) : Columns 1024 256 :=
  fun i k => u.getD (1024*i.val+k.val) 0

def honestZ (a : Profile) (v : Array F) (ch : ℕ → QuadShell.Challenge) : ResponseTensor 256 :=
  fun i k => algebraMap K L (signedResponse a v ch i k)

def ZConflict (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge) (radius : ℕ) :=
  SharedRow s (storedZ u) (signedColumns (signedResponse h.a v ch)) (radius + height h.a)

theorem response_image_action {m : ℕ} (s : Array F) (y : Columns 1024 m) (z : ResponseTensor m)
    (read : ∀ i k, z i k = algebraMap K L (scalar (y i k))) (j : Fin 1024) :
    responseImage s z j =
      algebraMap K L (scalar (Poly.action (QuadCompress.matrix s 1024 m) y 0 j)) := by
  let x := fun i k => scalar (y i k)
  have act : scalar (Poly.action (QuadCompress.matrix s 1024 m) y 0 j) = signedAction s x j :=
    signedColumns_action s x j
  exact (responseImage_base s x z read j).trans (congrArg (algebraMap K L) act.symm)

theorem stored_action (s u : Array F) (j : Fin 1024) :
    responseImage s (rawZ u) j =
      algebraMap K L (scalar (Poly.action (QuadCompress.matrix s 1024 256) (storedZ u) 0 j)) :=
  response_image_action s (storedZ u) (rawZ u) (fun _ _ => rfl) j

theorem honestZ_action (a : Profile) (s v : Array F) (ch : ℕ → QuadShell.Challenge)
    (j : Fin 1024) :
    responseImage s (honestZ a v ch) j = algebraMap K L (signedAction s (signedResponse a v ch) j) :=
  responseImage_base s (signedResponse a v ch) _ (fun _ _ => rfl) j

theorem honest_image (a : Profile) (s v : Array F) (ch : ℕ → QuadShell.Challenge)
    (j : Fin 1024) :
    responseImage s (honestZ a v ch) j =
      ∑ b : Fin (blocks a), convolution (imageLift (ch b.val))
        (fun k => algebraMap K L (scalar (blockProduct s v b.val k))) j := by
  rw [honestZ_action,signedResponse,honest_action,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact (Product.Fold.imageConvolution_base (ch b.val) _
    (fun k => scalar (blockProduct s v b.val k)) (fun _ => rfl) j).symm

end Cryptix.CertiAkita.Direct.Tail.Rows
