import CryptixProofs.CertiAkita.DirectSignedResponseBound
import CryptixProofs.CertiAkita.DirectSignedResponseCorner
import CryptixProofs.CertiAkita.DirectFoldResponseEquations

/-!
# From quadratic-field response sums to physical base-field entries

No range hypothesis is needed for these identities. The affine
shift is applied once to each live 16-bit word of the first tape.
The second tape is read as five raw nibbles per coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape shape Ranged)
open QuadField (scalar p)
open QuadSuccessor (balanced sum3 span)

private theorem limbExpansion {m : ℕ} (limbs : ℕ) (radix : Array E) (xs : List E)
    (i : Fin m) (k : Fin 1024) :
    responseZ m limbs radix (eqTable (xs.take 10)) (eqTable (xs.drop 10)) i k =
      ∑ j : Fin limbs, model radix[j.val]! * limbWeight xs (limbs*i.val+j.val) k := by
  unfold responseZ
  rw [sum_model,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [limbWeight,QuadField.model_mul,mul_left_comm]

private theorem limbOffset (h : Header) (i : Fin (8*h.x.profile.width)) (k : Fin 1024) :
    offsetZ h i k =
      ∑ j : Fin 3, model (powers (Reduction.Projection.scalar 65536) 8)[j.val]! *
        model (Reduction.Projection.scalar 2184) := by
  simp only [offsetZ,Pi.smul_apply,smul_eq_mul,responseZ₁,responseZ,sum_model]
  rw [getElem!_pos _ _ (by simp),Array.getElem_replicate,QuadField.model_one,one_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QuadField.model_mul,getElem!_pos (Array.replicate (24*h.x.profile.width) (1 : E)) _
    (by rw [Array.size_replicate];omega),Array.getElem_replicate,QuadField.model_one,
    mul_one,mul_comm]

private theorem regroup (a b c d : L) : a*(b*(c*d)) = c*(a*b*d) := by ring

private theorem distribute {n : ℕ} (x y : Fin n → L) (v : Fin n → Fin 3 → L)
    (w : Fin 3 → L) (bias : L) :
    (∑ i, x i * (y i * (∑ j, w j * v i j))) + (∑ j, w j * bias) =
      ∑ j, w j * ((∑ i, x i * y i * v i j) + bias) := by
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => regroup _ _ _ _

theorem totalZ₁_limbs (s : Shape) (h : Header) (u : Array F)
    (i : Fin (8*h.x.profile.width)) (k : Fin 1024) :
    totalZ₁ s h u i k = ∑ j : Fin 3, model (powers (Reduction.Projection.scalar 65536) 8)[j.val]! *
      sourceLimb s u (3*i.val+j.val) k := by
  simp only [totalZ₁,Pi.add_apply,limbOffset,responseTensor,Finset.sum_apply,sourceZ,
    Pi.smul_apply,smul_eq_mul,responseZ₁,limbExpansion]
  exact distribute (n:=2^(s.n+2))
    (fun t => cell u t.val) (fun t => model (nibble (corner (s.n+2) t.val)))
    (fun t j => limbWeight ((corner (s.n+2) t.val).drop 2) (3*i.val+j.val) k)
    (fun j => model (powers (Reduction.Projection.scalar 65536) 8)[j.val]!)
    (model (Reduction.Projection.scalar 2184))

theorem totalZ₂_limbs (s : Shape) (u : Array F) (i k : Fin 1024) :
    totalZ₂ s u i k = ∑ j : Fin 5, model (powers (Reduction.Projection.scalar 16) 32)[j.val]! *
      carriedLimb s u (5*i.val+j.val) k := by
  simp only [totalZ₂,responseTensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,responseZ₂,
    limbExpansion,Finset.mul_sum,carriedLimb]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

theorem totalZ₁_at (h : Header) (u : Array F) (i : Fin (8*h.x.profile.width)) (k : Fin 1024) :
    totalZ₁ (shape .first h.x.profile) h u i k = algebraMap K L (signedZ₁ h.x.profile u i k) := by
  rw [totalZ₁_limbs,signedZ₁,sum3,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have bound := signedZ₁_address h.x.profile i j k
  have fit := (shape .first h.x.profile).fits.1
  rw [sourceLimb_at _ _ _ _ (by omega),signed_eq _ u bound,cell,
    power_at _ (by omega),Reduction.Projection.scalar,QuadField.model_embed,
    QuadField.scalar_nat,Nat.cast_ofNat,map_mul,map_pow,map_ofNat]

theorem totalZ₂_at (a : Profile) (u : Array F) (i k : Fin 1024) :
    totalZ₂ (shape .second a) u i k = algebraMap K L (signedZ₂ u i k) := by
  rw [totalZ₂_limbs,signedZ₂,sum5,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have bound := signedZ₂_address a i j k
  have fit := (shape .second a).fits.2.1
  unfold Shape.active at fit
  rw [carriedLimb_at _ _ _ _ (by omega),cell,power_at _ (by omega),Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat,Nat.cast_ofNat,map_mul,map_pow,map_ofNat]

end Cryptix.CertiAkita.Direct.Product.Fold
