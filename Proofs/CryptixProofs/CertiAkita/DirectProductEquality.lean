import CryptixProofs.CertiAkita.DirectProductLoops

/-!
# Exact low-bit-first indexing of the in-place equality table

The expanding buffer holds a processed low prefix, the untouched
source suffix and a growing high prefix. Both grids used to evaluate
the public weights share this implementation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

private def grow (t : Array E) (x : E) (k : ℕ) : Array E :=
  (List.range k).foldl (fun b i => (b.set! i (b[i]! - b[i]!*x)).push (b[i]!*x)) t

private theorem grow_spec (t : Array E) (x : E) (k : ℕ) (fit : k ≤ t.size) :
    (grow t x k).size = t.size+k ∧
    (∀ i, i < t.size → model (grow t x k)[i]! =
      model t[i]! * (if i < k then 1-model x else 1)) ∧
    (∀ i, i < k → model (grow t x k)[t.size+i]! = model t[i]! * model x) := by
  induction k with
  | zero => simp [grow]
  | succ k ih =>
    obtain ⟨sz,lo,hi⟩ := ih (by omega)
    let a := grow t x k
    have step : grow t x (k+1) = (a.set! k (a[k]!-a[k]!*x)).push (a[k]!*x) := by
      unfold grow
      rw [List.range_succ,List.foldl_append]
      rfl
    have keep : model a[k]! = model t[k]! := by simpa using lo k (by omega)
    change a.size = _ at sz
    rw [step]
    refine ⟨by rw [Array.size_push,Array.size_set!,sz,Nat.add_assoc],?_,?_⟩
    · intro i ii
      rw [pushed,Array.size_set!,ite_eq_right (by omega)]
      by_cases eq : k = i
      · subst i
        rw [Array.getElem!_set!_self _ _ _ (by omega),QuadField.model_sub,QuadField.model_mul,
          keep,ite_eq_left (by omega)]
        ring
      · rw [Array.getElem!_set!_ne _ _ _ _ eq]
        have read := lo i ii
        by_cases small : i < k
        · rw [ite_eq_left (by omega : i < k+1)]
          rwa [ite_eq_left small] at read
        · rw [ite_eq_right (by omega : ¬ i < k+1)]
          rwa [ite_eq_right small] at read
    · intro i ii
      rw [pushed,Array.size_set!]
      by_cases eq : i = k
      · subst i
        rw [ite_eq_left sz.symm,QuadField.model_mul,keep]
      · rw [ite_eq_right (by omega),Array.getElem!_set!_ne _ _ _ _ (by omega)]
        exact hi i (by omega)

theorem table_fold (xs : List E) :
    eqTable xs = xs.foldl (fun t x => grow t x t.size) #[1] := by
  simp only [eqTable,grow,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,width,List.range_eq_range']
  rfl

theorem table (xs : List E) : (eqTable xs).size = 2^xs.length ∧
    ∀ i, i < 2^xs.length → model (eqTable xs)[i]! = basis (xs.map model) i := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,?_⟩
    intro i hi
    have : i = 0 := by simp at hi;omega
    subst i
    exact QuadField.model_one
  | append_singleton xs x ih =>
    obtain ⟨sz,atIndex⟩ := ih
    have step : eqTable (xs ++ [x]) = grow (eqTable xs) x (eqTable xs).size := by
      rw [table_fold,List.foldl_append,List.foldl_cons,List.foldl_nil,← table_fold]
    obtain ⟨len,lo,hi⟩ := grow_spec (eqTable xs) x _ (le_refl _)
    rw [step,List.length_append,List.length_singleton,pow_succ]
    refine ⟨by rw [len,sz];omega,?_⟩
    intro i ii
    rw [List.map_append,List.map_cons,List.map_nil,QuadCube.basis_append,List.length_map,
      QuadCube.basis_cons,show ∀ i, basis [] i = 1 by intro i;rfl,mul_one]
    by_cases small : i < 2^xs.length
    · have lt : i < (eqTable xs).size := by omega
      rw [lo i lt,ite_eq_left lt,atIndex i small,Nat.div_eq_of_lt small]
      rfl
    · let j := i-2^xs.length
      have ji : i = (eqTable xs).size+j := by dsimp [j];omega
      have jl : j < (eqTable xs).size := by omega
      have rem : i % 2^(xs.map model).length = j := by
        rw [List.length_map,ji,← sz,Nat.add_mod_left,Nat.mod_eq_of_lt jl]
      have div : i / 2^xs.length = 1 := by
        rw [ji,← sz,Nat.add_comm,Nat.add_div_right j (show 0 < (eqTable xs).size by omega),Nat.div_eq_of_lt jl]
      rw [← QuadCube.basis_mod _ i,rem,div,ji,hi j jl,atIndex j (by omega)]
      rfl

theorem table_size (xs : List E) : (eqTable xs).size = 2^xs.length := (table xs).1

theorem table_at (xs : List E) {i : ℕ} (h : i < 2^xs.length) :
    model (eqTable xs)[i]! = basis (xs.map model) i := (table xs).2 _ h

theorem grid_at (xs : List E) {i : ℕ} (len : 8 ≤ xs.length) (bound : i < 2^xs.length) :
    model ((grid xs).get i) = basis (xs.map model) i := by
  have cut := QuadCube.basis_append ((xs.take 8).map model) ((xs.drop 8).map model) i
  rw [← List.map_append,List.take_append_drop,List.length_map,List.length_take,
      Nat.min_eq_left len] at cut
  have small : i%256 < 2^(xs.take 8).length := by
    rw [List.length_take,Nat.min_eq_left len]
    omega
  have large : i/256 < 2^(xs.drop 8).length := by
    rw [Nat.div_lt_iff_lt_mul (by decide),List.length_drop,show 256 = 2^8 by rfl,← pow_add,
      Nat.sub_add_cancel len]
    exact bound
  have same := QuadCube.basis_mod ((xs.take 8).map model) i
  rw [List.length_map,List.length_take,Nat.min_eq_left len] at same
  rw [grid,Grid.get,QuadField.model_mul,table_at _ small,table_at _ large,cut,← same]
  rfl

end Cryptix.CertiAkita.Direct.Product
