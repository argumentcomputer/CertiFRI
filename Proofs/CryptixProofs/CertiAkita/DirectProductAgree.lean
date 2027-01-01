import CryptixProofs.CertiAkita.DirectProductCorners

/-!
# Restricting the equality kernel to the live main rows

The low eight equality factors are computed once by the verifier.
The high sum stops before the binary suffix. Each supported row
count is a multiple of 256, so the split introduces no partial row.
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

theorem shape_facts (s : Shape) : 8 ≤ s.n ∧ s.rows % 256 = 0 :=
  by obtain ⟨e,w⟩ := s; cases e <;> cases w <;> decide +kernel

theorem chi_swap (p q : List L) : chi p q = chi q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons x xs ih =>
    cases q with
    | nil => rfl
    | cons y ys => rw [chi,chi,ih,mul_comm x,mul_comm (1-x)]

theorem high_bound {n i : ℕ} (hn : 8 ≤ n) (hi : i < 2^n) : i/256 < 2^(n-8) := by
  rw [Nat.div_lt_iff_lt_mul (by decide),show 256=2^8 by rfl,← pow_add,Nat.sub_add_cancel hn]
  exact hi

theorem high_agree {n count : ℕ} (h : 8 ≤ n) (fit : count ≤ 2^n)
    (full : count%256 = 0) (rho : List E) (len : rho.length = n)
    (i : ℕ) (hi : i < 2^n) :
    model (sum (count/256) fun j =>
      (grid (corner n i)).hi[j]! * (grid rho).hi[j]!) =
    if i < count then basis ((rho.drop 8).map model) (i/256) else 0 := by
  have hhigh := high_bound h hi
  have low (k : Fin (count/256)) : k.val < 2^(n-8) := by
    have room : k.val*256 < 2^n := by omega
    have tmp := high_bound h room
    rwa [Nat.mul_div_cancel _ (by decide : 0 < 256)] at tmp
  have term (k : Fin (count/256)) :
      model ((grid (corner n i)).hi[k.val]! * (grid rho).hi[k.val]!) =
      (if i/256=k.val then 1 else 0) * basis ((rho.drop 8).map model) k.val := by
    rw [grid,grid,corner_drop i h,show 2^8=256 by rfl,QuadField.model_mul,
      table_at _ (by rw [corner_size]; exact low k),corner_model,
      table_at _ (by rw [List.length_drop,len];exact low k),basis_bits _ _ _ hhigh (low k)]
  rw [sum_model]
  split
  · next inside =>
    let j : Fin (count/256) := ⟨i/256,by omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [term,ite_eq_left (show i/256=j.val by rfl),one_mul]
    · intro k _ ne
      rw [term,ite_eq_right (fun eq => ne (Fin.ext eq.symm)),zero_mul]
  · next outside =>
    apply Finset.sum_eq_zero
    intro k _
    rw [term,ite_eq_right (by omega),zero_mul]

theorem agree_at {n count : ℕ} (h : 8 ≤ n) (fit : count ≤ 2^n)
    (full : count%256 = 0) (rho : List E) (len : rho.length = n)
    (i : ℕ) (hi : i < 2^(n+2)) :
    model (agree (corner (n+2) i) rho count) =
      if i/4 < count then basis (rho.map model) (i/4) else 0 := by
  have j : i/4 < 2^n := by rw [pow_add] at hi;omega
  have split := QuadCube.basis_append ((rho.take 8).map model) ((rho.drop 8).map model) (i/4)
  rw [← List.map_append,List.take_append_drop,List.length_map,List.length_take,len,
      Nat.min_eq_left h] at split
  have rem := QuadCube.basis_mod ((rho.take 8).map model) (i/4)
  rw [List.length_map,List.length_take,len,Nat.min_eq_left h] at rem
  rw [agree,corner_drop i (by omega : 2 ≤ n+2),Nat.add_sub_cancel,show 2^2=4 by rfl,
    QuadField.model_mul,high_agree h fit full rho len _ j,corner_take _ h,
    DigitCheck.same_weight,QuadSuccessor.Radix16.RangeSum.model_weight,corner_model,chi_swap,
    chi_bits _ 8 _ (by rw [List.length_map,List.length_take,len,Nat.min_eq_left h]),
    rem]
  split
  · exact split.symm
  · exact mul_zero _

end Cryptix.CertiAkita.Direct.Product
