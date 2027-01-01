import CryptixProofs.CertiAkita.LinkCombinedSample

/-!
# Quadratic reference function for the link sum-check

The first point coordinate selects the least significant bit. A
matrix address places the first index in the low half and the second
index in the high half, as in the two public opening marginals.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCube

open BookSum (K)
open Fp128.Ext (scalar)
open LinkCombined (Matrix)
open LinkWire (Transcript)
open LinkAxis (Index)

def cube (f : List K → K) : ℕ → List K → K
  | 0, xs => f xs
  | n+1, xs => cube f n (xs ++ [0]) + cube f n (xs ++ [1])

def LowDegree (n : ℕ) (f : List K → K) : Prop :=
  ∀ (xs : List K) (j : ℕ), xs.length + (j+1) = n →
    ∃ p : Polynomial K, p.natDegree ≤ 2 ∧ ∀ r : K, p.eval r = cube f j (xs ++ [r])

def basis (xs : List K) (i : ℕ) : K :=
  (xs.zipIdx.map (fun x => if i.testBit x.2 then x.1 else 1 - x.1)).prod

def address (t : Transcript) (i j : Index t) := i.val + 2^(t.nv/2) * j.val

def evaluate {t : Transcript} (X : Matrix t) (xs : List K) : K :=
  ∑ i, ∑ j, basis xs (address t i j) * X i j

def product {t : Transcript} (X Y : Matrix t) : List K → K :=
  fun xs => evaluate X xs * evaluate Y xs

theorem basis_cast (xs : Array Fp128.F) (i : ℕ) :
    basis (xs.toList.map scalar) i = BookRhs.basis xs i := by
  rw [basis,BookRhs.basis,List.zipIdx_map,List.map_map]
  rfl

theorem basis_mod (xs : List K) (i : ℕ) :
    basis xs (i % 2^xs.length) = basis xs i := by
  unfold basis
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  have live : x.2 < xs.length := by
    simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hx
  rw [Nat.testBit_mod_two_pow,decide_eq_true live,Bool.true_and]

theorem basis_append (xs ys : List K) (i : ℕ) :
    basis (xs ++ ys) i = basis xs i * basis ys (i / 2^xs.length) := by
  have shift : ys.zipIdx xs.length = ys.zipIdx.map (Prod.map id (· + xs.length)) :=
    (List.map_snd_add_zipIdx_eq_zipIdx (n := xs.length) (k := 0)).symm
  simp only [basis,List.zipIdx_append,List.map_append,List.prod_append,Nat.zero_add,
    shift,List.map_map,Function.comp_def,Prod.map,id_eq,Nat.testBit_div_two_pow]

theorem basis_singleton (r : K) (i : ℕ) :
    basis [r] i = if i.testBit 0 then r else 1-r := by
  simp [basis]

theorem basis_cons (r : K) (xs : List K) (i : ℕ) :
    basis (r :: xs) i = (if i.testBit 0 then r else 1-r) * basis xs (i/2) := by
  rw [show r :: xs = [r] ++ xs from rfl,basis_append,basis_singleton]
  rfl

end Cryptix.CertiAkita.LinkCube
