import Cryptix.CertiAkita.QuadProductCore
import CryptixProofs.CertiAkita.QuadTraceField

/-!
# The packed product computes the physical signed convolution

The packed multiplier sums over its first argument. The executable
passes the right polynomial there so that index j is the right-hand
coefficient in the field model. A wrapped product contributes with a
minus sign, before or after applying the inverse-variable substitution.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadProduct

open QuadField (F K p scalar scalar_mul scalar_sub scalar_zero)

variable {d : ℕ}

def lift (x : Poly p d) : Fin d → K := fun i => scalar (x i)

private theorem scalar_sum (n : ℕ) (f : ℕ → F) :
    scalar (Poly.sum n f) = ∑ i : Fin n, scalar (f i.val) := by
  induction n with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty,scalar_zero]
  | succ n ih =>
    rw [Poly.sum,QuadField.scalar_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem mul_convolution (P Q : Poly p d) :
    lift (Poly.mul Q P) = QuadTrace.convolution (lift P) (lift Q) := by
  funext k
  rw [lift,Poly.mul,scalar_sub,Poly.conv,Poly.conv,scalar_sum,scalar_sum,
    ← Finset.sum_sub_distrib,QuadTrace.convolution]
  refine Finset.sum_congr rfl fun j _ => ?_
  have live : j.val ≤ d + k.val := by omega
  by_cases h : j.val ≤ k.val
  · have low : k.val-j.val < d := by omega
    have high : ¬ d+k.val-j.val < d := by omega
    simp only [QuadTrace.convolutionTerm,h,live,↓reduceIte,↓reduceDIte,Poly.read,j.isLt,
      low,high,Fin.mul_zero,scalar_zero,sub_zero,scalar_mul,lift]
    exact mul_comm _ _
  · have high : d+k.val-j.val < d := by omega
    simp only [QuadTrace.convolutionTerm,h,live,↓reduceIte,↓reduceDIte,Poly.read,j.isLt,
      high,scalar_zero,zero_sub,scalar_mul,lift]
    exact congrArg Neg.neg (mul_comm _ _)

theorem model_sigmaNeg (Q : Poly p d) : lift (sigmaNeg Q) = QuadTrace.sigmaNeg (lift Q) := by
  funext i
  by_cases zero : i.val = 0
  · simp only [lift,sigmaNeg,QuadTrace.sigmaNeg,dite_eq_left zero,ite_eq_left zero]
  · simp only [lift,sigmaNeg,QuadTrace.sigmaNeg,QuadTrace.opposite,dite_eq_right zero,
      ite_eq_right zero,QuadField.scalar_neg]

theorem get_vector (f : Fin d → F) (i : Fin d) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

theorem multiply_eq (P Q : Poly p d) : (multiply P Q).get = Poly.mul Q P := by
  simp only [multiply,Poly.Packed.residue_correct]
  exact funext (get_vector _)

theorem model_multiply (P Q : Poly p d) :
    lift (multiply P Q).get = QuadTrace.convolution (lift P) (lift Q) := by
  rw [multiply_eq,mul_convolution]

theorem model_product (P Q : Poly p d) :
    lift (product P Q).get =
      QuadTrace.convolution (lift P) (QuadTrace.sigmaNeg (lift Q)) := by
  rw [product,model_multiply,model_sigmaNeg]

end Cryptix.CertiAkita.QuadProduct
