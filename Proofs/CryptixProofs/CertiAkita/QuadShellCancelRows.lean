import CryptixProofs.CertiAkita.QuadShellCancelFactors
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Integer rows for the p275 remainder map

The coefficient rows of reduction by a monic polynomial begin
with an identity block. Lifting the remaining entries above the
diagonal preserves the determinant. Each vanishing remainder
coefficient contributes one factor of p to the integer determinant.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell.Cancel

open Polynomial Matrix
open QuadField (p K)

variable {d : ℕ}

def row (g : K[X]) (i j : Fin d) := (X^j.val %ₘ g).coeff i.val

def changeRows (g : K[X]) : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
  if i.val < g.natDegree ∧ g.natDegree ≤ j.val then ((row g i j).val : ℤ)
  else if i = j then 1 else 0

theorem det_change (g : K[X]) : (changeRows (d := d) g).det = 1 := by
  have upper : (changeRows (d := d) g).IsUpperTriangular := by
    intro i j h
    have ne : i ≠ j := (ne_of_lt h).symm
    change j.val < i.val at h
    rw [changeRows,Matrix.of_apply,ite_eq_right (by omega),ite_eq_right ne]
  rw [Matrix.det_of_isUpperTriangular upper]
  exact Finset.prod_eq_one fun i _ => by
    rw [changeRows,Matrix.of_apply,ite_eq_right (by omega),ite_eq_left rfl]

variable {g : K[X]} (hm : g.Monic)
include hm

theorem cast_row {i : Fin d} (lo : i.val < g.natDegree) (j : Fin d) :
    ((changeRows g i j : ℤ) : K) = row g i j := by
  rw [changeRows,Matrix.of_apply]
  by_cases b : g.natDegree ≤ j.val
  · rw [ite_eq_left (And.intro lo b),Int.cast_natCast,ZMod.natCast_zmod_val]
  · have e : (X^j.val : K[X]) %ₘ g = X^j.val := by
      rw [modByMonic_eq_self_iff hm,degree_X_pow,degree_eq_natDegree hm.ne_zero]
      exact_mod_cast (lt_of_not_ge b)
    simp [b,row,e,coeff_X_pow,Fin.val_inj]

theorem remainder {a : Fin d → K} (hp : g ∣ Separation.encode a) (i : Fin d) :
    ∑ j, row g i j * a j = 0 := by
  have r : modByMonicHom g (Separation.encode a) = 0 := (modByMonic_eq_zero_iff_dvd hm).mpr hp
  have eq := congrArg (fun z : K[X] => z.coeff i.val) r
  simp only [Separation.encode,C_mul',map_sum,map_smul,finsetSum_coeff,
    AddMonoidAlgebra.coeff_smul_apply,modByMonicHom_apply,smul_eq_mul,coeff_zero] at eq
  exact (Finset.sum_congr rfl fun j _ => mul_comm (row g i j) (a j)).trans eq

theorem row_dvd {B : Matrix (Fin d) (Fin d) ℤ}
    (cols : ∀ j, g ∣ Separation.encode (fun i => (B i j : K)))
    (i j : Fin d) (hi : i.val < g.natDegree) :
    (p:ℤ) ∣ (changeRows (d := d) g * B) i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Matrix.mul_apply,Int.cast_sum]
  simp only [Int.cast_mul,cast_row hm hi]
  exact remainder hm (cols j) i

theorem divides {B : Matrix (Fin d) (Fin d) ℤ} (lt : g.natDegree < d)
    (cols : ∀ j, g ∣ Separation.encode (fun i => (B i j : K))) :
    (p:ℤ)^g.natDegree ∣ B.det := by
  have count : (Finset.univ.filter (fun i : Fin d => i.val < g.natDegree)).card =
      g.natDegree := by
    have cut : Finset.univ.filter (fun i : Fin d => i.val < g.natDegree) =
        Finset.Iio (⟨g.natDegree,lt⟩ : Fin d) := by
      ext i
      rw [Finset.mem_filter,Finset.mem_Iio,and_iff_right (Finset.mem_univ _)]
      rfl
    rw [cut,Fin.card_Iio]
  rw [← one_mul B.det,← det_change (d := d) g,← Matrix.det_mul,
    ← Matrix.det_transpose,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  refine dvd_mul_of_dvd_right ?_ _
  have prod : (∏ i : Fin d, if i.val < g.natDegree then (p:ℤ) else 1) = (p:ℤ)^g.natDegree := by
    rw [← Finset.prod_filter,Finset.prod_const,count]
  rw [← prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [Matrix.transpose_apply]
  split
  · next lo => exact row_dvd hm cols i _ lo
  · exact one_dvd _

end Cryptix.CertiAkita.QuadShell.Cancel
