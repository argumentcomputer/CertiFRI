import Cryptix.CertiAkita.QuadSuccessorSum
import CryptixProofs.CertiAkita.QuadSuccessorRadixSecurity

/-!
# Boolean indexing for the two sum-check stages

The low coordinate is bound first. Both the original and derived
columns include the implicit zero suffix through the full domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

def bits : ℕ → ℕ → List L
  | 0,_ => []
  | n+1,i => (if i.testBit 0 then 1 else 0) :: bits n (i/2)

theorem bits_size (n i : ℕ) : (bits n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [bits,List.length_cons,ih]

theorem enumerate (f : List L → L) (n : ℕ) :
    cube f n [] = ∑ i : Fin (2^n), f (bits n i.val) := by
  induction n generalizing f with
  | zero => simp [cube,bits]
  | succ n ih =>
    let slots : Fin (2^n) × Fin 2 ≃ Fin (2^(n+1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
    have lo (i : Fin (2^n)) : bits (n+1) (slots (i,0)).val = 0 :: bits n i.val := by
      change bits (n+1) (0 + 2*i.val) = _
      rw [bits,Nat.testBit_zero,show (0+2*i.val)/2=i.val by omega]
      simp
    have hi (i : Fin (2^n)) : bits (n+1) (slots (i,1)).val = 1 :: bits n i.val := by
      change bits (n+1) (1 + 2*i.val) = _
      rw [bits,Nat.testBit_zero,show (1+2*i.val)/2=i.val by omega]
      simp
    rw [← Equiv.sum_comp slots,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,lo,hi,Finset.sum_add_distrib]
    have line (r : L) : cube f n [r] = ∑ i : Fin (2^n), f (r :: bits n i.val) := by
      have eq := QuadCube.cube_append f [r] n []
      rw [List.append_nil,ih] at eq
      exact eq.symm
    rw [cube]
    exact congrArg₂ (· + ·) (line 0) (line 1)

theorem basis_bits (n i j : ℕ) (hi : i < 2^n) (hj : j < 2^n) :
    basis (bits n i) j = if i = j then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    rw [show i=0 by simpa using hi,show j=0 by simpa using hj]
    simp [bits,basis]
  | succ n ih =>
    rw [pow_succ] at hi hj
    rw [bits,QuadCube.basis_cons,ih _ _ (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with a|a <;>
      rcases Nat.mod_two_eq_zero_or_one j with b|b <;>
      simp [Nat.testBit_zero,a,b] <;> (try split_ifs) <;> first | rfl | omega

theorem at_bits {n : ℕ} (v : Table n) (j : Fin 5) (i : Fin (2^n)) :
    value v j (bits n i.val) = algebraMap K L (v i j) := by
  unfold value
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [basis_bits _ _ _ i.isLt i.isLt,ite_eq_left rfl,one_mul]
  · intro k _ ne
    rw [basis_bits _ _ _ i.isLt k.isLt,ite_eq_right (fun eq => ne (Fin.ext eq.symm)),zero_mul]

def chi : List L → List L → L
  | t::ts, x::xs => (t*x+(1-t)*(1-x)) * chi ts xs
  | _,_ => 1

theorem model_weight (ts xs : List E) :
    model (weight ts xs) = chi (ts.map model) (xs.map model) := by
  induction ts generalizing xs with
  | nil => cases xs <;> rfl
  | cons t ts ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [weight,List.map_cons,chi,QuadField.model_mul,QuadField.model_add,
        QuadField.model_sub,QuadField.model_one,ih]

theorem chi_bits (ts : List L) (n i : ℕ) (h : ts.length = n) :
    chi ts (bits n i) = basis ts i := by
  subst n
  induction ts generalizing i with
  | nil => simp [chi,basis]
  | cons t ts ih =>
    rw [List.length_cons,bits,chi,ih,QuadCube.basis_cons]
    split <;> simp

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
