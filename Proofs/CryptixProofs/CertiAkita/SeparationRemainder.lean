import CryptixProofs.CertiAkita.SeparationFactor
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Remainder coordinates as determinant-preserving row operations

The first four coefficients of the remainder modulo a monic quartic are
linear in the 64 input coefficients. The low four columns form an identity
matrix. Lifting only the correction above the diagonal keeps determinant
one over the integers. Thus four entire rows vanish modulo the prime.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Polynomial Matrix Fp128

def row (p : K[X]) (i j : Idx) := (X^j.val %ₘ p).coeff i.val

def lift (p : K[X]) : Matrix Idx Idx ℤ := Matrix.of fun i j =>
  if i.val < 4 ∧ 4 ≤ j.val then ((row p i j).val : ℤ)
  else if i = j then 1 else 0

theorem det_lift (p : K[X]) : (lift p).det = 1 := by
  have upper : (lift p).IsUpperTriangular := by
    intro i j h
    have ne : i ≠ j := (ne_of_lt h).symm
    change j.val < i.val at h
    rw [lift,Matrix.of_apply,ite_eq_right (by omega),ite_eq_right ne]
  rw [Matrix.det_of_isUpperTriangular upper]
  exact Finset.prod_eq_one fun i _ => by
    rw [lift,Matrix.of_apply,ite_eq_right (by omega),ite_eq_left rfl]

variable {p : K[X]} (hm : p.Monic) (hd : p.natDegree = 4)

include hm hd in
theorem cast_lift {i : Idx} (lo : i.val < 4) (j : Idx) :
    ((lift p i j : ℤ) : K) = row p i j := by
  rw [lift,Matrix.of_apply]
  by_cases b : 4 ≤ j.val
  · rw [ite_eq_left (And.intro lo b), Int.cast_natCast,ZMod.natCast_zmod_val]
  · have e : (X^j.val : K[X]) %ₘ p = X^j.val := by
      rw [modByMonic_eq_self_iff hm,degree_X_pow,degree_eq_natDegree hm.ne_zero,hd]
      exact_mod_cast (show j.val < 4 by omega)
    simp [b,row,e,coeff_X_pow,Fin.val_inj]

include hm in
theorem remainder_rows {a : Idx → K} (hp : p ∣ encode a) (i : Idx) :
    ∑ j, row p i j * a j = 0 := by
  have r : modByMonicHom p (encode a) = 0 := (modByMonic_eq_zero_iff_dvd hm).mpr hp
  have eq := congrArg (fun z : K[X] => z.coeff i.val) r
  simp only [encode,C_mul',map_sum,map_smul,finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,
    modByMonicHom_apply,smul_eq_mul,coeff_zero] at eq
  exact (Finset.sum_congr rfl fun j _ => mul_comm (row p i j) (a j)).trans eq

def residue (a : Idx → ℤ) (i : Idx) : K := (a i : K)

theorem reduce_shift (a : Idx → ℤ) (i j : Idx) :
    ((shift a i j : ℤ) : K) = shift (residue a) i j := by
  rw [shift,shift,Matrix.of_apply,Matrix.of_apply]
  split <;> simp [residue]

include hm hd in
theorem row_dvd {a : Idx → ℤ}
    (cols : ∀ j, p ∣ encode (fun r => shift (residue a) r j))
    (i j : Idx) (lo : i.val < 4) : (q:ℤ) ∣ (lift p * shift a) i j := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Matrix.mul_apply,Int.cast_sum]
  simp only [Int.cast_mul,cast_lift hm hd lo,reduce_shift]
  exact remainder_rows hm (cols j) i

end Cryptix.CertiAkita.Separation
