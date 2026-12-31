import Cryptix.CertiAkita.Coordinate
import CryptixProofs.CertiAkita.SeparationNative

/-!
# The paired challenge ring and its fourth Frobenius iterate

Map the executable negacyclic arithmetic into the quotient. The fourth
iterate fixes every element because the distinguished root has order
dividing 128 and the coefficient field has cardinality q. This uses
no assumption that the quotient is a field.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Polynomial Matrix Fp128

abbrev Carrier := AdjoinRoot (modulus 64 K)
abbrev quotient := AdjoinRoot.mk (modulus 64 K)

def represent (x : Poly q 64) : Carrier := quotient (encode (vec x))

theorem faithful : Function.Injective represent := by
  intro x y same
  have d := AdjoinRoot.mk_eq_mk.mp same
  have sub : encode (vec x - vec y) = encode (vec x) - encode (vec y) := by
    simp only [encode,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  rw [← sub] at d
  exact vec_injective (sub_eq_zero.mp (Classical.byContradiction (fun ne => proper ne d)))

theorem represent_mul (x y : Poly q 64) :
    represent (Poly.mul x y) = represent x * represent y := by
  rw [represent,mul,multiply]
  rfl

theorem root_period : AdjoinRoot.root (modulus 64 K) ^ 128 = 1 := by
  rw [show 128 = 64 * 2 by decide,pow_mul,wrap,neg_sq,one_pow]

theorem root_fixed :
    AdjoinRoot.root (modulus 64 K) ^ (q^4) = AdjoinRoot.root (modulus 64 K) := by
  have order : q^4 % 128 = 1 := by decide +kernel
  have exp := (Nat.mod_add_div (q^4) 128).symm
  rw [order] at exp
  rw [exp,pow_add,pow_mul,root_period,one_pow,mul_one,pow_one]

theorem fixed (x : Poly q 64) : represent x ^ (q^4) = represent x := by
  change quotient (encode (vec x)) ^ (q^4) = quotient (encode (vec x))
  rw [← map_pow,← iterateFrobenius_def]
  simp only [encode,map_sum,map_mul,map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have field (a : K) : a^(q^4) = a := by
    simpa only [K,ZMod.card] using FiniteField.pow_card_pow 4 a
  have c (a : K) : iterateFrobenius K[X] q 4 (C a) = C a := by
    rw [iterateFrobenius_def, ←map_pow,field]
  rw [c,iterateFrobenius_def,map_pow,AdjoinRoot.mk_X,root_fixed]

end Cryptix.CertiAkita.Separation
