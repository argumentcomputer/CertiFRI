import Cryptix.CertiAkita.DirectTailWeights
import CryptixProofs.CertiAkita.DirectFoldResponseMap
import CryptixProofs.CertiAkita.DirectSignedResponseCorner

/-!
# Separating the tail response from the lower batch

The third tape stores the response directly. Specializing the
radix decomposition to a single digit with weight one recovers
exactly the executable multiplier for each of the 256 columns.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable sum)
open Product (bank cell corner)
open Product.Fold (Pick Row selectRow responseRow responseZ responseMap response_at
  ResponseTensor limbWeight)

private theorem single_weight (high : Array E) (i : ℕ) :
    sum 1 (fun j => (#[1] : Array E)[j]! * high[1*i+j]!) = high[i]! := by
  apply QuadField.model_injective
  rw [Product.sum_model,Fin.sum_univ_one]
  simp only [Fin.val_zero,Nat.add_zero,QuadField.model_mul,
    show (#[1] : Array E)[0]! = 1 by rfl,QuadField.model_one,one_mul]

def zWeight (w : ℕ → L) (h : Header) (s : Array F) (xs : List E) :=
  responseRow w s 1024 256 1 (fun i => (eqTable ((h.prev.point.drop 8).take 8))[i]!)
    (eqTable (h.prev.point.take 2)) #[1] (eqTable (xs.take 10)) (eqTable (xs.drop 10))

theorem pick_response (w : ℕ → L) (h : Header) (s : Array F) (xs : List E) :
    Pick w 0 (fun a => Tail.response h s (bank a) xs) (zWeight w h s xs) := by
  have read := Pick.response (w:=w) s (le_refl 1024) 256 1
    (fun i => (eqTable ((h.prev.point.drop 8).take 8))[i]!) (eqTable (h.prev.point.take 2))
    #[1] (eqTable (xs.take 10)) (eqTable (xs.drop 10))
  refine read.change fun a => ?_
  simp only [Product.responseTerms,Tail.response,single_weight]

def zBasis (xs : List E) : ResponseTensor 256 := fun i => limbWeight xs i.val

theorem zBasis_eq (xs : List E) :
    responseZ 256 1 #[1] (eqTable (xs.take 10)) (eqTable (xs.drop 10)) = zBasis xs := by
  funext i k
  rw [responseZ,single_weight]
  rfl

theorem zWeight_at (r : Row) (h : Header) (s : Array F) (xs : List E) :
    zWeight (selectRow r) h s xs =
    responseMap s 256 (fun i => (eqTable ((h.prev.point.drop 8).take 8))[i]!)
      (eqTable (h.prev.point.take 2)) r (zBasis xs) := by
  rw [zWeight,response_at,zBasis_eq]

end Cryptix.CertiAkita.Direct.Tail.Rows
