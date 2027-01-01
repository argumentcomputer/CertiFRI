import CryptixProofs.CertiAkita.LinkLiftEval
import Mathlib.Tactic.FinCases

/-!
# Reconstructing the Goldilocks opening

The bit point is two and the component point is the quintic generator.
The factor of three therefore implements the defining relation exactly.
Division by four is performed in the extension field after the signed
integer diagonals have been reduced.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.P3
open Fp5Model (xElem)

private theorem bits_nat (z n : ℕ) :
    (∑ u : Fin n, (z / 2^u.val % 2) * 2^u.val) = z % 2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ u : Fin n, (z / 2^u.val % 2) * 2^u.val) + (z / 2^n % 2) * 2^n = _
    rw [ih,Nat.pow_succ,Nat.mod_mul,Nat.mul_comm (z / 2^n % 2)]

private theorem bits_cast {R : Type*} [CommRing R] (z : ℕ) (hz : z < 2^64) :
    (∑ u : Fin 64, (((z / 2^u.val % 2 : ℕ) : ℤ) : R) * 2^u.val) = (z : R) := by
  have eq := (bits_nat z 64).trans (Nat.mod_eq_of_lt hz)
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast]
    using congrArg (fun m : ℕ => (m : R)) eq

theorem left_two (x : Fp5Model) (a : Fin 5) :
    left x (2 : Fp5Model) a = Fp5Model.embedHom (component x a) := by
  have small : (component x a).val < 2^64 :=
    (component x a).val_lt.trans (by unfold Goldilocks.order; decide)
  unfold left digit
  rw [bits_cast _ small,Fp5Model.natCast_eq_embedHom,ZMod.natCast_zmod_val]

private theorem basis_pow (n : ℕ) (h : n < 5) : xElem ^ n = Fp5Model.basis n := by
  rcases n with _ | _ | _ | _ | _ | n
  · exact pow_zero _
  · exact pow_one _
  · exact pow_two _
  · rw [pow_succ,pow_two]
    rfl
  · rw [pow_succ,pow_succ,pow_two]
    rfl
  · omega

theorem expand (x : Fp5Model) :
    (∑ a : Fin 5, left x (2 : Fp5Model) a * xElem^a.val) = x := by
  have eq : (∑ a ∈ Finset.range 5, Fp5Model.coord x a * Fp5Model.basis a) = x :=
    Fp5Model.extData.sum_coord x
  rw [← Fin.sum_univ_eq_sum_range] at eq
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) eq
  rw [left_two,basis_pow a.val a.isLt]
  have coord : Fp5Model.embedHom (component x a) = Fp5Model.coord x a.val := by
    fin_cases a <;> rfl
  rw [coord]

theorem wrap {R : Type*} [CommRing R] (s : R) (root : s^5 = 3) (a b : Fin 5) :
    (factor a b : R) * s^(slot a b).val = s^a.val * s^b.val := by
  rw [← pow_add,factor,slot]
  by_cases carry : 5 ≤ a.val+b.val
  · rw [ite_eq_left carry,Int.cast_ofNat,← root,← pow_add]
    exact congrArg (s ^ ·) (show 5 + (a.val+b.val)%5 = a.val+b.val by omega)
  · rw [ite_eq_right carry,Int.cast_one,one_mul]
    exact congrArg (s ^ ·) (Nat.mod_eq_of_lt (by omega : a.val+b.val < 5))

/-- At any fifth root of three the five-term separated evaluation
collapses to one product. -/
theorem kernel_root {R : Type*} [CommRing R] (x y : Fp5Model) (r s : R) (root : s^5 = 3) :
    evalAt (kernel x y) r s =
      (∑ a : Fin 5, left x r a * s^a.val) * (∑ b : Fin 5, left y r b * s^b.val) := by
  rw [eval_kernel,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [right,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = left x r a * left y r b * ((factor a b : R) * s^(slot a b).val) := by ring
    _ = _ := by rw [wrap s root]; ring

theorem kernel_gold (x y : Fp5Model) :
    evalAt (kernel x y) (2 : Fp5Model) xElem = x * y := by
  have root : xElem^5 = 3 := by
    rw [Fp5Model.xElem_pow5,← Fp5Model.embedHom_apply,map_ofNat]
  rw [kernel_root x y _ _ root,expand,expand]

private theorem reorder {L : Type*} [Field L] (x y z : L) :
    x * (y * z) / 4 = x / 4 * y * z := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

theorem reduce_D (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model) :
    reduce (D Y A B) = ∑ i, ∑ j, ((Y i j : Fp5Model) / 4) * A i * B j := by
  simp only [reduce,eval_D_at,kernel_gold,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact reorder _ _ _

end Cryptix.CertiAkita.LinkLift
