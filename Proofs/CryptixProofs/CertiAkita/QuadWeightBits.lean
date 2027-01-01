import CryptixProofs.CertiAkita.QuadWeightTables
import CryptixProofs.CertiAkita.LinkBitsLookup

/-!
# The quadratic byte table and canonical bit polynomials

Eight table lookups use the same low-bit-first decomposition as the
integer diagonals. The exponent of bit i within byte j is 8*j+i.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (GoldilocksExt5)
open QuadField (E L model model_zero model_add)
open QuadKernel (powers byteValue table bits)

def bytePoly (r : L) (j b : ℕ) :=
  ∑ i : Fin 8, if b.testBit i.val then r^(8*j+i.val) else 0

theorem byte_model (r : E) (j b : ℕ) (hj : j < 8) :
    model (byteValue (powers r 63) j b) = bytePoly (model r) j b := by
  unfold byteValue bytePoly
  refine (fold_sum 8 _
    (fun i => if b.testBit i then model r ^ (8*j+i) else 0) 0 ?_).trans
    (by rw [model_zero,zero_add])
  intro acc i hi
  by_cases set : b.testBit i = true
  · simp only [ite_eq_left set,model_add,(powers_spec r 63).2 (8*j+i) (by omega)]
  · simp only [ite_eq_right set,add_zero]

theorem table_at (r : E) (j b : ℕ) (hj : j < 8) (hb : b < 256) :
    model ((table r).getD (j*256+b) 0) = bytePoly (model r) j b := by
  have live : j*256+b < 2048 := by omega
  simp only [table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left live,
    Option.getD_some,show (j*256+b)/256 = j by omega,show (j*256+b)%256 = b by omega]
  exact byte_model r j b hj

def wordPoly (r : L) (v : ℕ) :=
  ∑ i : Fin 64, if v.testBit i.val then r^i.val else 0

theorem split_word (r : L) (v : ℕ) :
    (∑ j : Fin 8, bytePoly r j.val ((v >>> (8*j.val)) % 256)) = wordPoly r v := by
  rw [wordPoly,← Equiv.sum_comp (finProdFinEquiv (m := 8) (n := 8))
    (fun i : Fin 64 => if v.testBit i.val then r^i.val else 0),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold bytePoly
  refine Finset.sum_congr rfl fun b _ => ?_
  have slot : (finProdFinEquiv (j,b)).val = b.val + 8*j.val := rfl
  rw [Nat.shiftRight_eq_div_pow,show 256 = 2^8 by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true b.isLt,Bool.true_and,Nat.testBit_div_two_pow,slot,Nat.add_comm b.val]

attribute [local irreducible] table powers

theorem model_bits (r : E) (v : ℕ) :
    model (bits (table r) v) = wordPoly (model r) v := by
  rw [bits,← split_word]
  refine (fold_sum 8 _ (fun j => bytePoly (model r) j ((v >>> (8*j)) % 256)) 0 ?_).trans
    (by rw [model_zero,zero_add])
  intro acc i hi
  rw [model_add,table_at _ i _ hi (Nat.mod_lt _ (by decide))]

theorem model_limb (r : E) (x : GoldilocksExt5) (a : Fin 5) :
    model (bits (table r) (x.toBasis.getD a.val .zero).toNat) =
      LinkLift.left x.toModel (model r) a := by
  rw [model_bits,LinkKernel.component_word,wordPoly,LinkLift.left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinkLift.digit_eq]
  split <;> simp

end Cryptix.CertiAkita.QuadWeight
