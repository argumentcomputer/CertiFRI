import CryptixProofs.CertiAkita.DirectFoldResponseMap
import CryptixProofs.CertiAkita.DirectFoldProjection

/-!
# A shared response tensor for all rows of each registered array

Every selected equation reads a linear projection of the same tensor.
The first tensor includes the nibble multiplier on each cell and the
constant 2184 shift on the all-ones grid. The second tensor uses the
carried coordinates directly. The unselected tail of the array is
handled by the same padded cell function as the verifier.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape)
open Reduction.Projection (scalar)

def responseTensor {m : ℕ} (s : Shape) (u : Array F) (f : List E → ResponseTensor m) :=
  ∑ i : Fin (2^(s.n+2)), cell u i.val • f (corner (s.n+2) i.val)

theorem response_against {m : ℕ} (s : Shape) (u : Array F) (f : List E → ResponseTensor m)
    (p : ResponseTensor m →ₗ[L] L) :
    against s u (fun xs => p (f xs)) = p (responseTensor s u f) := by
  simp only [against,responseTensor,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

def responseSource (w : ℕ → L) (h : Header) (s : Array F) (xs : List E) :=
  let rest := xs.drop 2
  model (nibble xs) * response₁ w h s (eqTable (rest.take 10)) (eqTable (rest.drop 10))

def responseOffset (w : ℕ → L) (h : Header) (s : Array F) :=
  model (scalar 2184) * response₁ w h s
    (Array.replicate 1024 1) (Array.replicate (24*h.x.profile.width) 1)

def sourceZ (h : Header) (xs : List E) :=
  let rest := xs.drop 2
  model (nibble xs) • responseZ₁ h (eqTable (rest.take 10)) (eqTable (rest.drop 10))

def offsetZ (h : Header) :=
  model (scalar 2184) • responseZ₁ h
    (Array.replicate 1024 1) (Array.replicate (24*h.x.profile.width) 1)

def totalZ₁ (s : Shape) (h : Header) (u : Array F) :=
  responseTensor s u (sourceZ h) + offsetZ h

def totalZ₂ (s : Shape) (u : Array F) :=
  responseTensor s u responseZ₂

theorem response_total₁ (r : Row) (s : Shape) (h : Header) (setup u : Array F) :
    against s u (responseSource (selectRow r) h setup) + responseOffset (selectRow r) h setup =
      responseMap₁ h setup r (totalZ₁ s h u) := by
  rw [totalZ₁,map_add,← response_against]
  simp only [against,responseSource,sourceZ,responseOffset,offsetZ,response₁_at,
    map_smul,smul_eq_mul]

theorem response_total₂ (r : Row) (s : Shape) (h : Second.Header) (setup u : Array F) :
    against s u (response₂ (selectRow r) h setup) =
      responseMap₂ h setup r (totalZ₂ s u) := by
  rw [totalZ₂,← response_against]
  simp only [against,response₂_at]

end Cryptix.CertiAkita.Direct.Product.Fold
