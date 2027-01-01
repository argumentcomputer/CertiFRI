import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Negacyclic convolution with the inverse-variable automorphism

The arrays store coefficients of degrees 0 through D−1. For each
output degree k the product uses all D right-hand coefficients.
Degree k+D contributes negatively because Xᴰ = −1. Reindexing the
right side by j ↦ −j mod D gives the signed correlation formula.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {D : ℕ}

def opposite (j : Fin D) : Fin D :=
  if h : j.val = 0 then j else ⟨D-j.val,by omega⟩

theorem opposite_twice (j : Fin D) : opposite (opposite j) = j := by
  by_cases zero : j.val = 0
  · simp [opposite,zero]
  · have nz : D-j.val ≠ 0 := by omega
    apply Fin.ext
    simp only [opposite,dite_eq_right zero,dite_eq_right nz]
    omega

variable {F : Type*} [CommRing F]

/-- X⁻ʲ = −X^(D−j) for 0 < j < D. -/
def sigmaNeg (Q : Fin D → F) (j : Fin D) : F :=
  if j.val = 0 then Q j else -Q (opposite j)

theorem sigmaNeg_twice (Q : Fin D → F) : sigmaNeg (sigmaNeg Q) = Q := by
  funext j
  by_cases zero : j.val = 0
  · simp only [sigmaNeg,ite_eq_left zero]
  · have opp : (opposite j).val = D-j.val := by rw [opposite,dite_eq_right zero]
    have nz : (opposite j).val ≠ 0 := by omega
    rw [sigmaNeg,ite_eq_right zero,sigmaNeg,ite_eq_right nz,opposite_twice,neg_neg]

def convolutionTerm (P Q : Fin D → F) (k j : Fin D) : F :=
  if h : j.val ≤ k.val then P ⟨k.val-j.val,by omega⟩ * Q j
  else -(P ⟨D+k.val-j.val,by omega⟩ * Q j)

def convolution (P Q : Fin D → F) (k : Fin D) : F :=
  ∑ j : Fin D, convolutionTerm P Q k j

def shifted (P : Fin D → F) (k j : Fin D) : F :=
  if h : j.val + k.val < D then P ⟨j.val+k.val,h⟩
  else -P ⟨j.val+k.val-D,by omega⟩

theorem inverse_term (P Q : Fin D → F) (k j : Fin D) :
    convolutionTerm P (sigmaNeg Q) k (opposite j) = shifted P k j * Q j := by
  by_cases zero : j.val = 0
  · have fixed : opposite j = j := by rw [opposite,dite_eq_left zero]
    have live : j.val ≤ k.val := by omega
    have low : j.val + k.val < D := by omega
    rw [fixed,convolutionTerm,dite_eq_left live,sigmaNeg,ite_eq_left zero,
      shifted,dite_eq_left low]
    simp only [zero,Nat.zero_add,Nat.sub_zero]
  · have opp : (opposite j).val = D-j.val := by rw [opposite,dite_eq_right zero]
    have nz : (opposite j).val ≠ 0 := by omega
    have sign : sigmaNeg Q (opposite j) = -Q j := by
      rw [sigmaNeg,ite_eq_right nz,opposite_twice]
    by_cases low : j.val + k.val < D
    · have late : ¬ (opposite j).val ≤ k.val := by omega
      rw [convolutionTerm,dite_eq_right late,sign,shifted,dite_eq_left low,mul_neg,neg_neg]
      simp only [show D+k.val-(opposite j).val = j.val+k.val by omega]
    · have early : (opposite j).val ≤ k.val := by omega
      rw [convolutionTerm,dite_eq_left early,sign,shifted,dite_eq_right low,mul_neg,neg_mul]
      simp only [show k.val-(opposite j).val = j.val+k.val-D by omega]

theorem convolution_inverse (P Q : Fin D → F) (k : Fin D) :
    convolution P (sigmaNeg Q) k = ∑ j : Fin D, shifted P k j * Q j := by
  let e : Equiv.Perm (Fin D) := (show Function.Involutive opposite from opposite_twice).toPerm
  rw [convolution,← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun j _ => inverse_term P Q k j

end Cryptix.CertiAkita.QuadTrace
