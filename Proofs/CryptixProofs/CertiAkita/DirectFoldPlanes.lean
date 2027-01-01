import CryptixProofs.CertiAkita.DirectFoldPanel
import CryptixProofs.CertiAkita.DirectFoldPrevious

/-!
# Recovering both partial images from physical radix planes

Each block contributes two groups of planes with the same radix,
first real and then imaginary. The scalar contraction with the
incoming point is a linear map of the recovered panel.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape)

def component (digits : ℕ) (radix : Array E) (x : Panel) (start : ℕ) (j : Fin 256) : L :=
  ∑ k : Fin digits, model radix[k.val]! * x (start+k.val) j

def unpack (digits start : ℕ) (radix : Array E) (x : Panel) (b : ℕ) (j : Fin 256) : L :=
  let i := start+2*digits*b
  component digits radix x i j + model QuadField.u * component digits radix x (i+digits) j

theorem unpack_add (digits start : ℕ) (radix : Array E) (x y : Panel) (b : ℕ) (j : Fin 256) :
    unpack digits start radix (x+y) b j =
      unpack digits start radix x b j + unpack digits start radix y b j := by
  simp only [unpack,component,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem unpack_scale (digits start : ℕ) (radix : Array E) (x : Panel) (a : L)
    (b : ℕ) (j : Fin 256) :
    unpack digits start radix (a • x) b j = a * unpack digits start radix x b j := by
  have e (i : ℕ) : component digits radix (a • x) i j = a * component digits radix x i j := by
    simp only [component,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp only [unpack,e]
  ring

def applyPoint (count digits start : ℕ) (direct blocks radix : Array E) : Panel →ₗ[L] L where
  toFun x := ∑ b : Fin count, ∑ j : Fin 256,
    model blocks[b.val]! * model direct[j.val]! * unpack digits start radix x b.val j
  map_add' x y := by simp only [unpack_add,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [unpack_scale,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem unpack_panel (digits start : ℕ) (radix : Array E) (g : Grid)
    (b : ℕ) (j : Fin 256) :
    unpack digits start radix (panel g) b j =
      let i := start+2*digits*b
      model g.lo[j.val]! *
        (slotSum radix g.hi digits i + model QuadField.u * slotSum radix g.hi digits (i+digits)) := by
  have e (i : ℕ) :
      component digits radix (panel g) i j = model g.lo[j.val]! * slotSum radix g.hi digits i := by
    simp only [component,panel,slotSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp only [unpack,e]
  ring

theorem apply_grid (count digits start : ℕ) (direct blocks radix : Array E) (g : Grid) :
    applyPoint count digits start direct blocks radix (panel g) =
      evaluationImage 256 count digits start direct blocks radix g.lo g.hi := by
  simp only [applyPoint,LinearMap.coe_mk,AddHom.coe_mk,evaluationImage,unpack_panel]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

def contraction₁ (h : Header) :=
  let m := h.x.profile.width
  applyPoint m 8 (96*m) (eqTable ((h.q.point.drop 2).take 8))
    (eqTable (h.q.point.drop (10+m.log2))) (powers (scalar 65536) 8)

def contraction₂ (h : Second.Header) :=
  applyPoint (Second.blocks h.a) 32 (5*1024*4) (eqTable ((h.previous.point.drop 2).take 8))
    (eqTable (h.previous.point.drop 20)) (powers (scalar 16) 32)

theorem contract₁ (h : Header) (g : Grid) : contraction₁ h (panel g) = evalImages₁ h g :=
  apply_grid _ _ _ _ _ _ _

theorem contract₂ (h : Second.Header) (g : Grid) : contraction₂ h (panel g) = evalImages₂ h g :=
  apply_grid _ _ _ _ _ _ _

end Cryptix.CertiAkita.Direct.Product.Fold
