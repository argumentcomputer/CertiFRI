import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Negacyclic multiplication for paired response separation

The column indexed by j represents the input shifted by j and negated
on wraparound. Its image in the quotient is exactly multiplication by
X^j. This representation works over the integers and over the pinned
prime field with the same coefficients.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Polynomial Matrix

variable {R : Type} [CommRing R] {n : ℕ}

def modulus (n : ℕ) (R : Type) [CommRing R] : R[X] := X^n + 1

theorem cyclo (R : Type) [CommRing R] :
    modulus 64 R = cyclotomic 128 R := by
  rw [show 128 = 2^(6+1) by decide,cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [modulus,Finset.sum_range_succ,add_comm]

def encode (a : Fin n → R) : R[X] := ∑ i, C (a i) * X^i.val

theorem at_index (a : Fin n → R) (i : Fin n) : (encode a).coeff i.val = a i := by
  simp [encode,Fin.val_inj]

theorem encode_ne {a : Fin n → R} (h : a ≠ 0) : encode a ≠ 0 := by
  intro e
  apply h
  funext i
  rw [← at_index a i,e,coeff_zero]
  rfl

theorem degree_lt (a : Fin n → R) [NeZero n] : (encode a).natDegree < n := by
  have h : (encode a).natDegree ≤ n-1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ i.val).trans
      (Nat.le_sub_one_of_lt i.isLt)
  exact lt_of_le_of_lt h (Nat.sub_lt (NeZero.pos n) (by decide))

def shift (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if _h : j.val ≤ i.val then a ⟨i.val-j.val,by omega⟩
    else -a ⟨n+i.val-j.val,by omega⟩

theorem wrap : (AdjoinRoot.root (modulus n R))^n = -1 := by
  have h := AdjoinRoot.mk_self (f := modulus n R)
  unfold modulus at *
  rw [map_add,map_pow,AdjoinRoot.mk_X,map_one] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem term (a : Fin n → R) (i j : Fin n) :
    let φ := AdjoinRoot.mk (modulus n R)
    φ (C (shift a (i+j) j) * X^(i+j).val) =
      φ (C (a i) * X^i.val) * (AdjoinRoot.root (modulus n R))^j.val := by
  intro φ
  simp only [shift,Matrix.of_apply,Fin.add_def]
  by_cases h : i.val + j.val < n
  · simp only [Nat.mod_eq_of_lt h, Nat.le_add_left,dite_true,Nat.add_sub_cancel,
      pow_add,←mul_assoc,map_mul,map_pow,φ,AdjoinRoot.mk_X]
  · have t : (i.val+j.val) % n = i.val+j.val-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have lo : ¬ j.val ≤ (i.val+j.val)%n := by omega
    have val : (⟨n+(i.val+j.val)%n-j.val,by omega⟩ : Fin n) = i := Fin.ext (by dsimp;omega)
    rw [dite_eq_right lo,val]
    simp only [map_mul,map_neg,map_pow,φ,AdjoinRoot.mk_X,mul_assoc,← pow_add]
    nth_rw 2 [show i.val+j.val = (i.val+j.val)%n+n by omega]
    rw [pow_add,wrap]
    ring

variable [NeZero n]

theorem column (a : Fin n → R) (j : Fin n) :
    let φ := AdjoinRoot.mk (modulus n R)
    φ (encode (fun i => shift a i j)) = φ (encode a) * (AdjoinRoot.root (modulus n R))^j.val := by
  intro φ
  rw [encode,encode,map_sum,map_sum,Finset.sum_mul,← Equiv.sum_comp (Equiv.addRight j)]
  exact Finset.sum_congr rfl fun i _ => term a i j

omit [NeZero n] in
theorem express (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    encode (M *ᵥ v) = ∑ j, encode (fun i => M i j) * C (v j) := by
  simp only [encode, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem multiply (a v : Fin n → R) :
    let φ := AdjoinRoot.mk (modulus n R)
    φ (encode (shift a *ᵥ v)) = φ (encode a) * φ (encode v) := by
  intro φ
  rw [express,map_sum]
  have hv : φ (encode v) = ∑ i, φ (C (v i) * X^i.val) := by rw [encode,map_sum]
  rw [hv,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, column, map_mul, map_pow, AdjoinRoot.mk_X]
  ring

theorem kills {a v : Fin n → R} (h : shift a *ᵥ v = 0) :
    modulus n R ∣ encode a * encode v := by
  rw [← AdjoinRoot.mk_eq_zero, map_mul,← multiply,h]
  simp [encode]

omit [NeZero n] in
theorem degree_modulus [Nontrivial R] : (modulus n R).natDegree = n := by
  rw [modulus, ← C_1 (R := R),natDegree_X_pow_add_C]

theorem proper [IsDomain R] {a : Fin n → R} (h : a ≠ 0) :
    ¬modulus n R ∣ encode a := by
  intro d
  have small := natDegree_le_of_dvd d (encode_ne h)
  rw [degree_modulus] at small
  exact (degree_lt a).not_ge small

theorem nonsingular {a : Fin 64 → ℤ} (ha : a ≠ 0) : (shift a).det ≠ 0 := by
  intro dz
  obtain ⟨v,hv,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dz
  have prime : Prime (modulus 64 ℤ) := by
    rw [cyclo]
    exact (cyclotomic.irreducible (by decide : 0 < 128)).prime
  exact (prime.dvd_or_dvd (kills zero)).elim (proper ha) (proper hv)

end Cryptix.CertiAkita.Separation
