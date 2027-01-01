import CryptixProofs.CertiAkita.QuadField
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Quadratic link sumcheck on a square matrix

An input point starts with the bits of the first index. The remaining
bits index the second axis. All cells of the power-of-two domain occur
in the sums, including the zero suffix of a padded source.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCube

abbrev L := QuadField.L
abbrev Index (n : ℕ) := Fin (2^(n/2))
abbrev Matrix (n : ℕ) := Index n → Index n → L

def cube (f : List L → L) : ℕ → List L → L
  | 0, xs => f xs
  | n+1, xs => cube f n (xs ++ [0]) + cube f n (xs ++ [1])

def LowDegree (n : ℕ) (f : List L → L) : Prop :=
  ∀ (xs : List L) (j : ℕ), xs.length + (j+1) = n →
    ∃ p : Polynomial L, p.natDegree ≤ 2 ∧ ∀ r : L, p.eval r = cube f j (xs ++ [r])

def basis (xs : List L) (i : ℕ) : L :=
  (xs.zipIdx.map (fun x => if i.testBit x.2 then x.1 else 1-x.1)).prod

def evaluate (n : ℕ) (X : Matrix n) (xs : List L) : L :=
  ∑ i, ∑ j, basis (xs.take (n/2)) i.val * basis (xs.drop (n/2)) j.val * X i j

def dot (n : ℕ) (X Y : Matrix n) : L := ∑ i, ∑ j, X i j * Y i j

def product (n : ℕ) (X Y : Matrix n) (xs : List L) : L :=
  evaluate n X xs * evaluate n Y xs

def address (n : ℕ) (i j : Index n) : ℕ := i.val + 2^(n/2)*j.val

theorem address_lt (n : ℕ) (sel : n = 30 ∨ n = 32) (i j : Index n) :
    address n i j < 2^n := by
  have even : n/2 + n/2 = n := by omega
  have bound := Nat.mul_le_mul_left (2^(n/2)) j.isLt
  rw [Nat.mul_succ,← Nat.pow_add,even] at bound
  rw [address,Nat.add_comm]
  exact (Nat.add_lt_add_left i.isLt _).trans_le bound

theorem address_iff (n : ℕ) (i j a b : Index n) :
    address n i j = address n a b ↔ i = a ∧ j = b := by
  constructor
  · intro h
    have same : (j,i) = (b,a) :=
      (finProdFinEquiv (m := 2^(n/2)) (n := 2^(n/2))).injective (Fin.ext h)
    exact ⟨congrArg Prod.snd same,congrArg Prod.fst same⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem basis_mod (xs : List L) (i : ℕ) :
    basis xs (i % 2^xs.length) = basis xs i := by
  unfold basis
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  have live : x.2 < xs.length := by
    simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hx
  rw [Nat.testBit_mod_two_pow,decide_eq_true live,Bool.true_and]

theorem basis_append (xs ys : List L) (i : ℕ) :
    basis (xs ++ ys) i = basis xs i * basis ys (i / 2^xs.length) := by
  have shift : ys.zipIdx xs.length = ys.zipIdx.map (Prod.map id (· + xs.length)) :=
    (List.map_snd_add_zipIdx_eq_zipIdx (n := xs.length) (k := 0)).symm
  simp only [basis,List.zipIdx_append,List.map_append,List.prod_append,Nat.zero_add,
    shift,List.map_map,Function.comp_def,Prod.map,id_eq,Nat.testBit_div_two_pow]

theorem basis_cons (r : L) (xs : List L) (i : ℕ) :
    basis (r :: xs) i = (if i.testBit 0 then r else 1-r) * basis xs (i/2) := by
  have single : basis [r] i = if i.testBit 0 then r else 1-r := by simp [basis]
  rw [show r :: xs = [r] ++ xs from rfl,basis_append,single]
  rfl

/-- Partial input lists shorter than one axis see only the low bits.
For longer lists the usual quotient and remainder recover both indices. -/
theorem basis_split (n : ℕ) (xs : List L) (i j : Index n) :
    basis xs (address n i j) =
      basis (xs.take (n/2)) i.val * basis (xs.drop (n/2)) j.val := by
  by_cases enough : n/2 ≤ xs.length
  · have cut := congrArg (fun ys => basis ys (address n i j)) (List.take_append_drop (n/2) xs)
    have len : (xs.take (n/2)).length = n/2 := by rw [List.length_take,Nat.min_eq_left enough]
    calc
      _ = basis (xs.take (n/2) ++ xs.drop (n/2)) (address n i j) := cut.symm
      _ = _ := by
        rw [basis_append,← basis_mod (xs.take (n/2)) (address n i j),len,address,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  · have short : xs.length ≤ n/2 := by omega
    have off : address n i j = i.val + 2^xs.length * (2^(n/2-xs.length)*j.val) := by
      rw [address,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le short]
    rw [List.take_of_length_le short,List.drop_eq_nil_of_le short,
      show basis [] j.val = 1 by simp [basis],mul_one,
      ← basis_mod xs (address n i j),off,Nat.add_mul_mod_self_left,basis_mod]

theorem evaluate_flat (n : ℕ) (X : Matrix n) (xs : List L) :
    evaluate n X xs = ∑ i, ∑ j, basis xs (address n i j) * X i j := by
  simp only [evaluate,basis_split]

end Cryptix.CertiAkita.QuadCube
