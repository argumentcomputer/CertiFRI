import CryptixProofs.CertiAkita.WideSupplySlots
import CryptixProofs.CertiWHIR.Theory.Multilinear

/-!
# Two sparse updates of the wide four-bit LogUp table

The low coordinate distinguishes slots 14 and 15. All other bits
of both slots are one. We first prove interpolation in an arbitrary
commutative ring and then project both components of the executable
quintic correction.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideSlotsMle

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Multilinear
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Hop4Air (evalCore16LogupLeaves)
open WideAir (E)
open scoped Classical

abbrev Bits := Fin 4 → Bool

def address (low : Bool) (i : Fin 4) := if i = 0 then low else true

theorem index14 : natOfBits (address false) = 14 := by
  rw [natOfBits,Fin.sum_univ_four]
  decide

theorem index15 : natOfBits (address true) = 15 := by
  rw [natOfBits,Fin.sum_univ_four]
  decide

section Ring
variable {F : Type} [CommRing F]

def patch (x y : F) (b : Bits) :=
  (if natOfBits b = 14 then x else 0) + (if natOfBits b = 15 then y else 0)

theorem weight (low : Bool) (r : Fin 4 → F) :
    eqPoly (fun i => bitF (address low i)) r =
      (if low then r 0 else 1 - r 0) * (r 1 * r 2 * r 3) := by
  rw [eqPoly,Fin.prod_univ_four]
  cases low <;> simp [address,mul_assoc]

private theorem one_slot (a : Bits) (x : F) (r : Fin 4 → F) :
    mleEval (fun b => if natOfBits b = natOfBits a then x else 0) r =
      eqPoly (fun i => bitF (a i)) r * x := by
  rw [mleEval,Finset.sum_eq_single a]
  · rw [ite_eq_left rfl,mul_comm]
  · intro b _ ne
    rw [ite_eq_right (fun eq => ne (natOfBits_injective eq)),zero_mul]
  · simp

theorem interpolate (x y : F) (r : Fin 4 → F) :
    mleEval (patch x y) r =
      (1 - r 0) * (r 1 * r 2 * r 3) * x + r 0 * (r 1 * r 2 * r 3) * y := by
  have a := one_slot (address false) x r
  have b := one_slot (address true) y r
  rw [index14,weight] at a
  rw [index15,weight] at b
  unfold patch
  rw [mleEval_add]
  exact congrArg₂ (· + ·) a b

theorem update (base : Bits → F) (x y : F) (r : Fin 4 → F) :
    mleEval (fun i => base i + patch x y i) r =
      mleEval base r +
        ((1 - r 0) * (r 1 * r 2 * r 3) * x + r 0 * (r 1 * r 2 * r 3) * y) := by
  rw [mleEval_add,interpolate]

end Ring

def model (p : E × E) := (p.1.toModel,p.2.toModel)

def point (r : Fin 4 → E) (i : Fin 4) := (r i).toModel

def num (α β : E) (w : MacroRow E) :=
  patch (WideAir.slot14 α β w).1.toModel (WideAir.slot15 α β w).1.toModel

def den (α β : E) (w : MacroRow E) :=
  patch (WideAir.slot14 α β w).2.toModel (WideAir.slot15 α β w).2.toModel

attribute [local irreducible] WideAir.slot14 WideAir.slot15

theorem folded (α β : E) (w : MacroRow E) (r : Fin 4 → E) :
    model (WideAir.foldedCorrection α β (r 0) (r 1) (r 2) (r 3) w) =
      (mleEval (num α β w) (point r),mleEval (den α β w) (point r)) := by
  simp only [model,WideAir.foldedCorrection,WideAir.addPair,WideAir.scale,
    GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_mul,GoldilocksExt5.toModel_sub,
    GoldilocksExt5.toModel_one,num,den,interpolate,point]

theorem corrected (α β : E) (w : MacroRow E) (r : Fin 4 → E) (old : E × E) :
    model (WideAir.addPair old (WideAir.foldedCorrection α β (r 0) (r 1) (r 2) (r 3) w)) =
      (old.1.toModel + mleEval (num α β w) (point r),
       old.2.toModel + mleEval (den α β w) (point r)) := by
  have plus (d : E × E) :
      model (WideAir.addPair old d) =
        (old.1.toModel + (model d).1,old.2.toModel + (model d).2) :=
    Prod.ext (GoldilocksExt5.toModel_add old.1 d.1) (GoldilocksExt5.toModel_add old.2 d.2)
  rw [plus,folded]

end Cryptix.CertiAkita.WideSlotsMle
