import Cryptix.CertiAkita.LinkAxis
import CryptixProofs.CertiAkita.LinkLiftArray
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound

/-!
# The executable signed-diagonal reduction

Each row of 127 little-endian coefficients is evaluated by Horner
doubling in the base field. Collecting the five results in the quintic
basis gives the polynomial evaluation used by the integer lift.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Exec.Ext5AirSound
  (toZMod_ofNat gl_toZMod_zero gl_toZMod_neg gl_toZMod_add)
open LinkLift (component evalAt unflatten)
open Fp5Model (embedHom xElem)

theorem signed_model (x : ℤ) : (signed x).toZMod = (x : GoldilocksField) := by
  cases x with
  | ofNat n =>
    rw [signed,toZMod_ofNat]
    exact (Int.cast_natCast _).symm
  | negSucc n => rw [signed,gl_toZMod_neg,toZMod_ofNat,Int.cast_negSucc]

private theorem horner_step {R : Type*} [CommRing R] (f : ℕ → R) (start n : ℕ) :
    (∑ u : Fin n, f (start+1+u.val) * 2^u.val) +
      (∑ u : Fin n, f (start+1+u.val) * 2^u.val) + f start =
      ∑ u : Fin (n+1), f (start+u.val) * 2^u.val := by
  have shift : (∑ u : Fin n, f (start+u.succ.val) * 2^u.succ.val) =
      (∑ u : Fin n, f (start+1+u.val) * 2^u.val) * 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.val_succ,show start+(u.val+1) = start+1+u.val by omega,pow_succ,mul_assoc]
  rw [Fin.sum_univ_succ,shift,Fin.val_zero,Nat.add_zero,pow_zero,mul_one]
  ring

theorem atTwo_model (xs : Array ℤ) (start n : ℕ) :
    embedHom (atTwo xs start n).toZMod =
      ∑ u : Fin n, (xs.getD (start+u.val) 0 : Fp5Model) * 2^u.val := by
  induction n generalizing start with
  | zero => rw [atTwo,gl_toZMod_zero,map_zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [atTwo,gl_toZMod_add,gl_toZMod_add,signed_model,map_add,map_add,map_intCast,ih]
    exact horner_step (fun j => (xs.getD j 0 : Fp5Model)) start n

attribute [local irreducible] atTwo

theorem moment_component (xs : Array ℤ) (k : Fin 5) :
    component (momentValue xs).toModel k = (atTwo xs (k.val*127) 127).toZMod := by
  fin_cases k <;> rfl

theorem moment_model (xs : Array ℤ) :
    (momentValue xs).toModel = evalAt (unflatten xs) (2 : Fp5Model) xElem := by
  refine (LinkLift.expand (momentValue xs).toModel).symm.trans ?_
  rw [evalAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinkLift.left_two,moment_component,atTwo_model,Finset.sum_mul]
  rfl

end Cryptix.CertiAkita.LinkAxis
