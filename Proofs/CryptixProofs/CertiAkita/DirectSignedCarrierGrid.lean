import CryptixProofs.CertiAkita.DirectFoldDigits
import CryptixProofs.CertiAkita.DirectFoldImagesBlocks

/-!
# Reading a signed carrier row on an arbitrary grid

The executable weights first transpose the low grid against the
requested row, then pair that transpose with a challenge lane.
Swapping the two indices places the lane on the left of the
negacyclic convolution. The remaining digit weights reconstruct
the real and imaginary components of the same panel.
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

open QuadSuccessor.Radix16.Fusion (transpose transpose_dot)

theorem transpose_swap {d : ℕ} (w x y : Fin d → L) :
    (∑ j, transpose w x j * y j) = ∑ i, transpose w y i * x i := by
  simp only [transpose,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have swap : QuadTrace.shifted w j i = QuadTrace.shifted w i j := by
    simp only [QuadTrace.shifted,Nat.add_comm i.val j.val]
  rw [swap,mul_right_comm]

theorem carried_spike (v : QuadShell.Challenge) (low : Array E) (j : Fin 256) :
    carried (spike (1633+j.val)) 256 v low =
      convolution (liftCarrier (fun k => QuadField.scalar v[k.val]!))
        (fun k => model low[k.val]!) j := by
  unfold carried twist
  rw [transpose_swap,← transpose_dot]
  simp only [spike,Nat.add_left_cancel_iff,Fin.val_inj,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

def carrierLin {d : ℕ} (x : Fin d → L) (j : Fin d) : (Fin d → L) →ₗ[L] L where
  toFun y := convolution x y j
  map_add' y z := by
    rw [convolution,convolution,convolution,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold convolutionTerm
    split <;> simp only [Pi.add_apply,mul_add,neg_add]
  map_smul' a y := by
    rw [convolution,convolution,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold convolutionTerm
    split <;> simp only [Pi.smul_apply,smul_eq_mul,mul_neg,mul_left_comm]

theorem carrierLin_apply {d : ℕ} (x y : Fin d → L) (j : Fin d) :
    carrierLin x j y = convolution x y j := rfl

def carrierAction (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 256) : Panel →ₗ[L] L where
  toFun p := ∑ b : Fin count,
    carrierLin (liftCarrier (fun k => QuadField.scalar (ch b.val)[k.val]!)) j
      (unpack digits start radix p b.val)
  map_add' x y := by
    have e (b : ℕ) : unpack digits start radix (x+y) b =
        unpack digits start radix x b + unpack digits start radix y b :=
      funext (unpack_add digits start radix x y b)
    simp only [e,map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    have e (b : ℕ) : unpack digits start radix (a • x) b =
        a • unpack digits start radix x b := funext (unpack_scale digits start radix x a b)
    simp only [e,map_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]

theorem carrierAction_apply (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 256) (p : Panel) :
    carrierAction count digits start radix ch j p =
      ∑ b : Fin count, convolution (liftCarrier (fun k => QuadField.scalar (ch b.val)[k.val]!))
        (unpack digits start radix p b.val) j := by
  simp only [carrierAction,LinearMap.coe_mk,AddHom.coe_mk,carrierLin_apply]

theorem carrierRows_grid (count digits start : ℕ) (radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (j : Fin 256) (g : Grid) :
    carrierAction count digits start radix ch j (panel g) =
      carrierRows count digits start radix ch g.lo g.hi j := by
  simp only [carrierAction,LinearMap.coe_mk,AddHom.coe_mk,carrierRows]
  refine Finset.sum_congr rfl fun b _ => ?_
  let i := start+2*digits*b.val
  let r := slotSum radix g.hi digits i + model QuadField.u * slotSum radix g.hi digits (i+digits)
  have e : unpack digits start radix (panel g) b.val =
      r • (fun k : Fin 256 => model g.lo[k.val]!) := by
    funext k
    exact (unpack_panel digits start radix g b.val k).trans (mul_comm _ _)
  rw [e,map_smul,smul_eq_mul,carrierLin_apply,carried_spike,mul_comm]

end Cryptix.CertiAkita.Direct.Product.Fold
