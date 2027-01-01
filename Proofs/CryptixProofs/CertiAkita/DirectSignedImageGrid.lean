import CryptixProofs.CertiAkita.DirectSignedImageLift

/-!
# Reassembling 1024 image coefficients from the verifier grid

The four image slices are consecutive quarters of 256 coefficients.
Each slice has its own group of radix planes. Their linear assembly
commutes with the signed challenge acting by negacyclic multiplication.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open QuadTrace (convolution)
open Reduction.Projection (Grid)

def imageSlice (j : Fin 1024) : Fin 4 := ⟨j.val/256,by omega⟩
def imageWithin (j : Fin 1024) : Fin 256 := ⟨j.val%256,by omega⟩

theorem imageAddress (j : Fin 1024) :
    (imageSlice j).val*256+(imageWithin j).val = j.val := by
  unfold imageSlice imageWithin
  dsimp only
  omega

def assembleT (digits start : ℕ) (radix : Array E) (b : ℕ) :
    Panel →ₗ[L] (Fin 1024 → L) where
  toFun x j := component digits radix x
    (start+4*digits*b+digits*(imageSlice j).val) (imageWithin j)
  map_add' x y := by
    funext j
    simp only [component,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [component,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem assembleT_apply (digits start : ℕ) (radix : Array E) (b : ℕ) (x : Panel) (j : Fin 1024) :
    assembleT digits start radix b x j =
      component digits radix x (start+4*digits*b+digits*(imageSlice j).val) (imageWithin j) := rfl

theorem assembleT_grid (digits start : ℕ) (radix : Array E) (b : ℕ) (g : Grid) :
    assembleT digits start radix b (panel g) =
      ∑ k : Fin 4, slotSum radix g.hi digits (start+4*digits*b+digits*k.val) •
        imageQuarter g.lo k := by
  funext j
  rw [assembleT_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem (imageSlice j)
    (Finset.mem_univ _)]
  · rw [Pi.smul_apply,smul_eq_mul,imageQuarter,ite_eq_left (by rfl)]
    simp only [component,panel,slotSum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [imageWithin]; dsimp only; ac_rfl
  · intro k _ ne
    have diff : j.val/256 ≠ k.val := fun eq => ne (Fin.ext eq.symm)
    rw [Pi.smul_apply,smul_eq_mul,imageQuarter,ite_eq_right diff,QuadField.model_zero,mul_zero]

def signedImageAction (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) : Panel →ₗ[L] L where
  toFun x := ∑ b : Fin count, carrierLin (imageLift (ch b.val)) j
    (assembleT digits start radix b.val x)
  map_add' x y := by simp only [map_add,Finset.sum_add_distrib]
  map_smul' a x := by simp only [map_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]

theorem signedImageAction_apply (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) (x : Panel) :
    signedImageAction count digits start radix ch j x =
      ∑ b : Fin count, convolution (imageLift (ch b.val))
        (assembleT digits start radix b.val x) j := by
  simp only [signedImageAction,LinearMap.coe_mk,AddHom.coe_mk,carrierLin_apply]

theorem signedImageAction_grid (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 1024) (g : Grid) :
    signedImageAction count digits start radix ch j (panel g) =
      imageRows (by decide : 4*256 ≤ 1024) count digits start radix ch g.lo g.hi j := by
  simp only [signedImageAction,LinearMap.coe_mk,AddHom.coe_mk,assembleT_grid,map_sum,
    map_smul,smul_eq_mul]
  simp only [carrierLin_apply,imageRows,lifted_image]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Cryptix.CertiAkita.Direct.Product.Fold
