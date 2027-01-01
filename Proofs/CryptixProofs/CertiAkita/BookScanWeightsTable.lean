import Cryptix.CertiAkita.BookScan
import CryptixProofs.CertiAkita.BookRhsField

/-!
# Boolean equality tables in low-bit-first order

Appending a coordinate doubles the table. The lower half carries
the factor 1−x and the upper half carries x. The proof identifies
the bit at the boundary and every lower bit separately.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookScan.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_zero scalar_add scalar_one scalar_sub)
open BookRhs (basis)


theorem eqs_push (xs : Array F) (x : F) :
    eqs (xs.push x) = expand (eqs xs) x := by
  rw [eqs,Array.foldl_push]
  rfl

private theorem push_induction {P : Array F → Prop} (xs : Array F)
    (nil : P #[]) (step : ∀ ys y, P ys → P (ys.push y)) : P xs := by
  have aux (ys : List F) : P ys.toArray := by
    induction ys using List.reverseRecOn with
    | nil => exact nil
    | append_singleton ys y ih =>
      rw [← List.push_toArray]
      exact step ys.toArray y ih
  simpa only [Array.toArray_toList] using aux xs.toList

theorem eqs_size (xs : Array F) : (eqs xs).size = 2^xs.size := by
  induction xs using push_induction with
  | nil => rfl
  | step ys y ih =>
    rw [eqs_push,expand,Array.size_append,Array.size_map,Array.size_map,ih,Array.size_push,
      Nat.pow_succ,Nat.mul_two]

theorem basis_push (xs : Array F) (x : F) (i : ℕ) :
    basis (xs.push x) i =
      basis xs i * (if i.testBit xs.size then scalar x else 1 - scalar x) := by
  simp only [basis,Array.toList_push,List.zipIdx_append,List.zipIdx_singleton,
    Nat.zero_add,Array.length_toList,List.map_append,List.map_cons,List.map_nil,
    List.prod_append,List.prod_cons,List.prod_nil,mul_one]

theorem basis_high (xs : Array F) (i : ℕ) :
    basis xs (2^xs.size + i) = basis xs i := by
  unfold basis
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  have lt : x.2 < xs.size := by
    simpa only [Nat.add_zero,Array.length_toList] using List.snd_lt_of_mem_zipIdx hx
  rw [Nat.testBit_two_pow_add_gt lt]

theorem expand_low (v : Array F) (x : F) (i : ℕ) (hi : i < v.size) :
    cell (expand v x) i = cell v i * (1-x) := by
  have hit : i < (v.map fun a => a * (1-x)).size := by simpa only [Array.size_map] using hi
  rw [cell,expand,Array.getD_eq_getD_getElem?,Array.getElem?_append_left hit,
    Array.getElem?_map,cell,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi]
  rfl

theorem expand_high (v : Array F) (x : F) (i : ℕ) (hi : i < v.size) :
    cell (expand v x) (v.size+i) = cell v i * x := by
  have hit : (v.map fun a => a * (1-x)).size ≤ v.size+i := by
    rw [Array.size_map]
    exact Nat.le_add_right _ _
  rw [cell,expand,Array.getD_eq_getD_getElem?,Array.getElem?_append_right hit,
    Array.size_map,Nat.add_sub_cancel_left,Array.getElem?_map,cell,
    Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi]
  rfl

theorem scalar_eqs (xs : Array F) (i : ℕ) (hi : i < 2^xs.size) :
    scalar (cell (eqs xs) i) = basis xs i := by
  induction xs using push_induction generalizing i with
  | nil =>
    have zero : i = 0 := by simpa using hi
    subst i
    rfl
  | step xs x ih =>
    rw [eqs_push,basis_push]
    rw [Array.size_push,Nat.pow_succ] at hi
    by_cases small : i < 2^xs.size
    · have live : i < (eqs xs).size := by rw [eqs_size]; exact small
      rw [expand_low _ _ _ live,scalar_mul,ih _ small,scalar_sub,scalar_one,
        Nat.testBit_lt_two_pow small]
      rfl
    · let j := i - 2^xs.size
      have low : j < 2^xs.size := by dsimp only [j]; omega
      have live : j < (eqs xs).size := by rw [eqs_size]; exact low
      have addr : i = 2^xs.size+j := by dsimp only [j]; omega
      have upper := expand_high (eqs xs) x j live
      rw [eqs_size] at upper
      rw [addr,upper,scalar_mul,ih _ low,basis_high,Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow low]
      rfl

/-- The exact out-of-bounds behavior of the public setup query table. -/
def table (xs : Array F) (i : ℕ) : K :=
  if i < 2^xs.size then basis xs i else 0

theorem scalar_table (xs : Array F) (i : ℕ) :
    scalar (cell (eqs xs) i) = table xs i := by
  unfold table
  split
  · exact scalar_eqs xs i (by assumption)
  · rename_i outside
    have late : (eqs xs).size ≤ i := by rw [eqs_size]; exact Nat.le_of_not_gt outside
    rw [cell,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none late]
    exact scalar_zero

end Cryptix.CertiAkita.BookScan.Model
