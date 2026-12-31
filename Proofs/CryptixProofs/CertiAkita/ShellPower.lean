import Cryptix.CertiAkita.ShellPower
import CryptixProofs.CertiAkita.ShellCancel

/-!
# Frobenius on each signed-unit challenge ring

The multiplicative order of the prime modulo twice the dimension
determines the number of Frobenius iterations. Reduction of the root's
exponent uses that order. The ambient quotient is a commutative ring,
and this fixed-point argument does not require it to be a field.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation.Shell

open Polynomial Matrix Fp128
open Fp128.UnitShell (Profile)

abbrev Carrier (p : Profile) := AdjoinRoot (modulus p.d K)

def represent (p : Profile) (x : Poly q p.d) : Carrier p :=
  AdjoinRoot.mk (modulus p.d K) (encode (vec x))

theorem faithful (p : Profile) : Function.Injective (represent p) := by
  intro x y same
  have d := AdjoinRoot.mk_eq_mk.mp same
  have sub : encode (vec x - vec y) = encode (vec x) - encode (vec y) := by
    simp only [encode,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  rw [←sub] at d
  have eq : vec x = vec y := sub_eq_zero.mp (Classical.byContradiction (fun ne => proper ne d))
  exact eq

theorem represent_mul (p : Profile) (x y : Poly q p.d) :
    represent p (Poly.mul x y) = represent p x * represent p y := by
  rw [represent,mul,multiply]
  rfl

theorem unit_value (p : Profile) : represent p Poly.one = 1 := by
  rw [represent,encode,Finset.sum_eq_single 0]
  · rw [Fin.val_zero,pow_zero,mul_one]
    change AdjoinRoot.mk (modulus p.d K) (C (1:K)) = 1
    rw [map_one,map_one]
  · intro i _ ne
    have z : vec (Poly.one : Poly q p.d) i = 0 := by
      unfold vec Poly.one Poly.mono
      rw [ite_eq_right (fun e : i.val = 0 => ne (Fin.ext e))]
      rfl
    rw [z,map_zero,zero_mul]
  · simp

theorem period (p : Profile) :
    AdjoinRoot.root (modulus p.d K) ^ (2*p.d) = 1 := by
  rw [Nat.mul_comm,pow_mul,wrap,neg_sq,one_pow]

theorem exponent_mod (p : Profile) : q^(factorSize p) % (2*p.d) = 1 := by
  have h := pow_orderOf_eq_one (root p)
  rw [order_root] at h
  have eq := congrArg (fun a : (ZMod (2*p.d))ˣ => (a : ZMod (2*p.d))) h
  rw [Units.val_pow_eq_pow_val,Units.val_one,root,ZMod.coe_unitOfCoprime,pow_one,←Nat.cast_pow] at eq
  have mod : q^(factorSize p) ≡ 1 [MOD 2*p.d] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (eq.trans Nat.cast_one.symm)
  unfold Nat.ModEq at mod
  exact mod.trans (Nat.mod_eq_of_lt (by cases p <;> decide : 1 < 2*p.d))

theorem root_fixed (p : Profile) :
    AdjoinRoot.root (modulus p.d K) ^ (q^(factorSize p)) = AdjoinRoot.root (modulus p.d K) := by
  have eq := (Nat.mod_add_div (q^(factorSize p)) (2*p.d)).symm
  rw [exponent_mod] at eq
  rw [eq,pow_add,pow_mul,period,one_pow,mul_one,pow_one]

theorem fixed (p : Profile) (x : Poly q p.d) :
    represent p x ^ (q^(factorSize p)) = represent p x := by
  rw [represent,←map_pow,←iterateFrobenius_def]
  simp only [encode,map_sum,map_mul,map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have field (a : K) : a^(q^(factorSize p)) = a := by
    simpa only [K,ZMod.card] using FiniteField.pow_card_pow (factorSize p) a
  have c (a : K) : iterateFrobenius K[X] q (factorSize p) (C a) = C a := by
    rw [iterateFrobenius_def,←map_pow,field]
  rw [c,iterateFrobenius_def,map_pow,AdjoinRoot.mk_X,root_fixed]

end Cryptix.CertiAkita.Separation.Shell
