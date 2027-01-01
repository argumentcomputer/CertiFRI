import Cryptix.CertiAkita.DirectForkInverse
import Cryptix.CertiAkita.QuadSuccessor
import CryptixProofs.CertiAkita.QuadPartialResponseRing
import CryptixProofs.CertiAkita.QuadPartialBoundRing

/-!
# Transporting a checked quotient to the response ring

The same inverse acts on all four residue classes. A product check
in dimension 256 implies two-sided cancellation in dimension 1024,
including coefficients that wrap through X^1024 = −1.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)

open QuadPartial (iota_mul convolution_assoc convolution_comm)

theorem minus_left {d : ℕ} {R : Type} [CommRing R] (x y z : Fin d → R) :
    convolution (x-y) z = convolution x z - convolution y z := by
  funext k
  rw [Pi.sub_apply,convolution,convolution,convolution,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold convolutionTerm
  split <;> simp only [Pi.sub_apply,sub_mul]
  ring

theorem minus_right {d : ℕ} {R : Type} [CommRing R] (x y z : Fin d → R) :
    convolution x (y-z) = convolution x y - convolution x z := by
  funext k
  rw [Pi.sub_apply,convolution,convolution,convolution,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold convolutionTerm
  split <;> simp only [Pi.sub_apply,mul_sub]
  ring

def raised (c : Challenge) := iota (lift c.get)
def step (c d : Challenge) := iota (lift (delta c d))

theorem step_eq (c d : Challenge) : step c d = raised c - raised d := by
  funext i
  simp only [step,raised,Pi.sub_apply,iota]
  split
  · rfl
  · exact (sub_self _).symm

theorem unit_stride : iota (lift one) = lift (Poly.one : Poly p 1024) := by
  funext i
  simp only [iota,lift,one,unitPoly,Poly.one,Poly.mono]
  by_cases h : i.val = 0
  · simp [h]
  rw [ite_eq_right h,QuadField.scalar_zero]
  split
  · rw [ite_eq_right (by omega),QuadField.scalar_zero]
  · rfl

private theorem unit_poly {d : ℕ} (x : Poly p d) :
    convolution (lift (Poly.one : Poly p d)) (lift x) = lift x := by
  rw [← QuadProduct.mul_convolution,Poly.mul_one]

theorem unit_times {d : ℕ} (x : Fin d → K) :
    convolution (lift (Poly.one : Poly p d)) x = x :=
  unit_poly (d:=d) (fun i => x i)

theorem stride_unit {c d k : Challenge} (ok : inverse? c d = some k) :
    convolution (raised k) (step c d) = lift (Poly.one : Poly p 1024) := by
  rw [raised,step,iota_mul,← QuadProduct.model_multiply,inverse_spec ok]
  have point : (Vector.ofFn one).get = one := funext (QuadProduct.get_vector one)
  rw [point,unit_stride]

theorem cancel_step {c d k : Challenge} (ok : inverse? c d = some k) (x : Fin 1024 → K) :
    convolution (raised k) (convolution (step c d) x) = x := by
  rw [← convolution_assoc,stride_unit ok,unit_times]

theorem apply_step {c d k : Challenge} (ok : inverse? c d = some k) (x : Fin 1024 → K) :
    convolution (step c d) (convolution (raised k) x) = x := by
  rw [← convolution_assoc,convolution_comm (step c d),stride_unit ok,unit_times]

theorem cancel_step_injective {c d k : Challenge} (ok : inverse? c d = some k) :
    Function.Injective (convolution (step c d)) :=
  Function.LeftInverse.injective (cancel_step ok)

end Cryptix.CertiAkita.Direct.Fork
