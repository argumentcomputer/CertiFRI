import Cryptix.CertiAkita.RingLaws
import CryptixProofs.CertiAkita.QuadPartialFold
import CryptixProofs.CertiAkita.QuadMatrixCommitField

/-!
# Linear combinations of full p275 ring products

Associativity is inherited from the executable negacyclic product.
The two sum identities keep the order of the matrix and challenge
arguments explicit, including the sign of wrapped coefficients.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadField (p K)
open QuadTrace (convolution convolutionTerm)
open QuadProduct (lift)

variable {d : ℕ}

private theorem lifted_assoc (x y z : Poly p d) :
    convolution (convolution (lift x) (lift y)) (lift z) =
      convolution (lift x) (convolution (lift y) (lift z)) := by
  simp only [← QuadProduct.mul_convolution,Poly.mul_assoc]

theorem convolution_assoc (x y z : Fin d → K) :
    convolution (convolution x y) z = convolution x (convolution y z) :=
  lifted_assoc (d := d) (fun i => x i) (fun i => y i) (fun i => z i)

variable {I : Type} [Fintype I]

theorem sum_left (f : I → Fin d → K) (z : Fin d → K) (k : Fin d) :
    convolution (fun r => ∑ i, f i r) z k = ∑ i, convolution (f i) z k := by
  simp only [convolution]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases small : r.val ≤ k.val
  · simp only [convolutionTerm,dite_eq_left small,Finset.sum_mul]
  · simp only [convolutionTerm,dite_eq_right small,Finset.sum_mul,Finset.sum_neg_distrib]

theorem sum_scaled_right (c : Fin d → K) (f : I → Fin d → K) (w : I → K) (k : Fin d) :
    convolution c (fun r => ∑ i, w i * f i r) k =
      ∑ i, w i * convolution c (f i) k := by
  simp only [convolution,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases small : r.val ≤ k.val
  · simp only [convolutionTerm,dite_eq_left small,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  · simp only [convolutionTerm,dite_eq_right small,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

theorem sum_right (c : Fin d → K) (f : I → Fin d → K) (k : Fin d) :
    convolution c (fun r => ∑ i, f i r) k = ∑ i, convolution c (f i) k := by
  simpa only [one_mul] using sum_scaled_right c f (fun _ => 1) k

end Cryptix.CertiAkita.QuadPartial
