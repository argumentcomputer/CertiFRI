import CryptixProofs.CertiAkita.QuadWeightSpec

/-!
# Tables used by the quadratic weight evaluator

The powers table starts at one. The Boolean evaluation table doubles
at every appended coordinate, with the appended bit at the high end.
The statements concern actual array lookups in the executable field.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open QuadField (E L model model_one model_add model_mul model_sub)
open QuadKernel (powers eqs expand)
open QuadCube (basis)

theorem fold_sum (n : ℕ) (step : E → ℕ → E) (term : ℕ → L) (init : E)
    (h : ∀ a i, i < n → model (step a i) = model a + term i) :
    model ((List.range n).foldl step init) = model init + ∑ i : Fin n, term i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      h _ n (Nat.lt_succ_self _),ih (fun a i hi => h a i (by omega)),
      Fin.sum_univ_castSucc,add_assoc]
    rfl

theorem powers_spec (x : E) (n : ℕ) :
    (powers x n).size = n+1 ∧
    ∀ i, i ≤ n → model ((powers x n).getD i 0) = model x ^ i := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [pow_zero]
    exact model_one
  | succ n ih =>
    have step : powers x (n+1) =
        (powers x n).push ((powers x n).getD n 0 * x) := by
      simp only [powers,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step]
    refine ⟨by rw [Array.size_push,ih.1],?_⟩
    intro i hi
    by_cases low : i ≤ n
    · rw [Array.getD_eq_getD_getElem?,Array.getElem?_push_lt (by rw [ih.1]; omega),
        Option.getD_some,Array.getElem_eq_getD 0]
      exact ih.2 i low
    · have pos : i = (powers x n).size := by rw [ih.1]; omega
      rw [pos,Array.getD_eq_getD_getElem?,Array.getElem?_push_size,Option.getD_some,
        model_mul,ih.2 n (Nat.le_refl _),ih.1,pow_succ]

private theorem push_induction {P : Array E → Prop} (xs : Array E)
    (nil : P #[]) (step : ∀ ys y, P ys → P (ys.push y)) : P xs := by
  have aux (ys : List E) : P ys.toArray := by
    induction ys using List.reverseRecOn with
    | nil => exact nil
    | append_singleton ys y ih =>
      rw [← List.push_toArray]
      exact step ys.toArray y ih
  simpa only [Array.toArray_toList] using aux xs.toList

private theorem eqs_push (xs : Array E) (x : E) :
    eqs (xs.push x) = expand (eqs xs) x := by
  rw [eqs,Array.foldl_push]
  rfl

theorem eqs_size (xs : Array E) : (eqs xs).size = 2^xs.size := by
  induction xs using push_induction with
  | nil => rfl
  | step ys y ih =>
    rw [eqs_push,expand,Array.size_append,Array.size_map,Array.size_map,ih,Array.size_push,
      Nat.pow_succ,Nat.mul_two]

private theorem basis_push (xs : Array E) (x : E) (i : ℕ) :
    basis ((xs.push x).toList.map model) i =
      basis (xs.toList.map model) i * (if i.testBit xs.size then model x else 1-model x) := by
  simp only [basis,Array.toList_push,List.map_append,List.zipIdx_append,List.map_cons,List.map_nil,
    List.zipIdx_singleton,Nat.zero_add,List.length_map,Array.length_toList,
    List.prod_append,List.prod_cons,List.prod_nil,mul_one]

private theorem basis_high (xs : Array E) (i : ℕ) :
    basis (xs.toList.map model) (2^xs.size+i) = basis (xs.toList.map model) i := by
  unfold basis
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  have lt : x.2 < xs.size := by
    simpa only [Nat.add_zero,List.length_map,Array.length_toList] using List.snd_lt_of_mem_zipIdx hx
  rw [Nat.testBit_two_pow_add_gt lt]

private theorem low (v : Array E) (x : E) (i : ℕ) (hi : i < v.size) :
    (expand v x).getD i 0 = v.getD i 0 * (1-x) := by
  have hit : i < (v.map fun a => a * (1-x)).size := by simpa only [Array.size_map] using hi
  rw [expand,Array.getD_eq_getD_getElem?,Array.getElem?_append_left hit,Array.getElem?_map,
    Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi]
  rfl

private theorem high (v : Array E) (x : E) (i : ℕ) (hi : i < v.size) :
    (expand v x).getD (v.size+i) 0 = v.getD i 0 * x := by
  have hit : (v.map fun a => a * (1-x)).size ≤ v.size+i := by
    rw [Array.size_map]
    exact Nat.le_add_right _ _
  rw [expand,Array.getD_eq_getD_getElem?,Array.getElem?_append_right hit,Array.size_map,
    Nat.add_sub_cancel_left,Array.getElem?_map,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi]
  rfl

theorem model_eqs (xs : Array E) (i : ℕ) (hi : i < 2^xs.size) :
    model ((eqs xs).getD i 0) = basis (xs.toList.map model) i := by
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
      rw [low _ _ _ live,model_mul,ih _ small,model_sub,model_one,Nat.testBit_lt_two_pow small]
      rfl
    · let j := i - 2^xs.size
      have bound : j < 2^xs.size := by dsimp only [j]; omega
      have live : j < (eqs xs).size := by rw [eqs_size]; exact bound
      have addr : i = 2^xs.size+j := by dsimp only [j]; omega
      have upper := high (eqs xs) x j live
      rw [eqs_size] at upper
      rw [addr,upper,model_mul,ih _ bound,basis_high,Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow bound]
      rfl

end Cryptix.CertiAkita.QuadWeight
