import CryptixProofs.CertiAkita.DirectProductWeights
import CryptixProofs.CertiAkita.DirectRangeDigits

/-!
# Boolean restrictions of the five upper coefficients

The two low bits address four adjacent signed digits. The packed
binary suffix starts at a fourfold offset in the product cube but
at the original row offset in the range cube.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape lanes Opened)
open QuadSuccessor.Radix16.RangeSum (bits bits_size basis_bits chi chi_bits)
open QuadSuccessor.Nibble (value)
open QuadField (scalar)

def real (xs : List L) := xs.map QuadField.equiv.symm

theorem real_model (xs : List L) : (real xs).map model = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change model (QuadField.equiv.symm x) :: (real xs).map model = _
    rw [ih]
    exact congrArg (· :: xs) (QuadField.equiv.apply_symm_apply x)

theorem model_real (xs : List E) : real (xs.map model) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change QuadField.equiv.symm (model x) :: real (xs.map model) = _
    rw [ih]
    exact congrArg (· :: xs) (QuadField.equiv.symm_apply_apply x)

def corner (n i : ℕ) := real (bits n i)
theorem corner_model (n i : ℕ) : (corner n i).map model = bits n i := real_model _
theorem corner_size (n i : ℕ) : (corner n i).length = n := by rw [corner,real,List.length_map,bits_size]

theorem bits_cut (k n i : ℕ) (le : k ≤ n) :
    bits n i = bits k (i % 2^k) ++ bits (n-k) (i/2^k) := by
  induction k generalizing n i with
  | zero => simp [bits]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [bits,bits,ih n (i/2) (by omega),List.cons_append,Nat.testBit_mod_two_pow,
        decide_eq_true (show 0 < k+1 by omega),Bool.true_and,
        Nat.succ_sub_succ_eq_sub,pow_succ',← Nat.div_div_eq_div_mul]
      have rem : i % (2*2^k)/2 = i/2 % 2^k := by
        rw [Nat.mod_mul (a:=2),Nat.add_mul_div_left _ _ (by decide : 0 < 2),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2)),Nat.zero_add]
      rw [rem]

theorem corner_take {k n : ℕ} (i : ℕ) (le : k ≤ n) :
    (corner n i).take k = corner k (i%2^k) := by
  unfold corner real
  rw [bits_cut k n i le,List.map_append,List.take_append_of_le_length
    (by rw [List.length_map,bits_size]),List.take_of_length_le (by rw [List.length_map,bits_size])]

theorem corner_drop {k n : ℕ} (i : ℕ) (le : k ≤ n) :
    (corner n i).drop k = corner (n-k) (i/2^k) := by
  unfold corner real
  rw [bits_cut k n i le,List.map_append,List.drop_append_of_le_length
    (by rw [List.length_map,bits_size]),List.drop_eq_nil_of_le (by rw [List.length_map,bits_size]),
    List.nil_append]

theorem lane_at (a : E) (n i : ℕ) :
    model (laneWeight (bank a) (corner (n+2) i)) = model a ^ (1890+i%4) := by
  rw [laneWeight,sum_model,corner_take i (by omega : 2 ≤ n+2),show 2^2=4 by rfl]
  let j : Fin 4 := ⟨i%4,by omega⟩
  have low (k : Fin 4) :
      model (eqTable (corner 2 (i%4)))[k.val]! = if j = k then 1 else 0 := by
    rw [table_at _ (by rw [corner_size];exact k.isLt),corner_model,basis_bits 2 _ _
      j.isLt k.isLt]
    simp only [j,Fin.ext_iff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [QuadField.model_mul,low,ite_eq_left rfl,one_mul,power_at _ (by omega : 1890+j.val < 1894)]
  · intro k _ ne
    rw [QuadField.model_mul,low,ite_eq_right (Ne.symm ne),zero_mul]

theorem bit_at {n i count j : ℕ} (wide : 8 ≤ n) (hi : i < 2^(n+2))
    (hj : j < 73728) (fit : count+73728 ≤ 2^n) :
    model (bit (corner (n+2) i) count j) = if i = 4*count+j then 1 else 0 := by
  have div : i/4 < 2^n := by rw [pow_add] at hi;omega
  have len : 8 ≤ (corner n (i/4)).length := by rwa [corner_size]
  rw [bit,QuadField.model_mul,corner_take i (by omega : 2 ≤ n+2),
    corner_drop i (by omega : 2 ≤ n+2),Nat.add_sub_cancel,show 2^2=4 by rfl,
    table_at _ (by rw [corner_size];omega),grid_at _ len (by rw [corner_size];omega),
    corner_model,corner_model,basis_bits 2 _ _ (by omega) (by omega),
    basis_bits n _ _ div (by omega)]
  split_ifs <;> first | rfl | omega

end Cryptix.CertiAkita.Direct.Product
