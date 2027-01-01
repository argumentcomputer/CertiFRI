import CryptixProofs.CertiAkita.QuadWeightSpec
import CryptixProofs.CertiAkita.QuadBatchData

/-!
# Integer moment evaluation for the candidate link

The polynomial uses coefficients representing four times the
committed field elements. Mapping the signed representatives back
into the quadratic field is exact for every base-field matrix. A
bound on the integers is needed separately for a change of modulus.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadDot

open QuadField (K L)
open QuadCube (Index)
open LinkAxis (Axes)
open LinkLift (D Diagonals evalAt)
open QuadWeight (view)

abbrev Base (n : ℕ) := Index n → Index n → K

variable {n : ℕ}

def embedded (X : Base n) : QuadCube.Matrix n :=
  fun i j => algebraMap K L (X i j)

def unscaled (X : Base n) (a : Axes) : Diagonals :=
  D (fun i j => (X i j).valMinAbs) (view n a.a) (view n a.b)

def moments (X : Base n) (a : Axes) : Diagonals :=
  D (fun i j => (4 * X i j).valMinAbs) (view n a.a) (view n a.b)

def weighted (X : Base n) (a : Axes) (r s : L) : L :=
  ∑ i, ∑ j, embedded X i j *
    (4 * evalAt (LinkLift.kernel (view n a.a i) (view n a.b j)) r s)

theorem cast_center (x : K) : (x.valMinAbs : L) = algebraMap K L x := by
  rw [← map_intCast (algebraMap K L),ZMod.coe_valMinAbs]

attribute [local irreducible] LinkLift.evalAt LinkLift.kernel view

theorem weighted_unscaled (X : Base n) (a : Axes) (r s : L) :
    weighted X a r s = 4 * evalAt (unscaled X a) r s := by
  rw [weighted,unscaled,LinkLift.eval_D_at,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cast_center,embedded]
  exact mul_left_comm ..

theorem weighted_scaled (X : Base n) (a : Axes) (r s : L) :
    weighted X a r s = evalAt (moments X a) r s := by
  have casts (m : ℕ) : algebraMap K L (m : K) = (m : L) := by rw [map_natCast]
  have four : algebraMap K L 4 = 4 := by simpa only [Nat.cast_ofNat] using casts 4
  rw [weighted,moments,LinkLift.eval_D_at]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cast_center,map_mul,four,embedded,mul_assoc]
  exact mul_left_comm ..

theorem moments_eq (X : Base n) (a : Axes) (r s : L) :
    evalAt (moments X a) r s = 4 * evalAt (unscaled X a) r s :=
  (weighted_scaled X a r s).symm.trans (weighted_unscaled X a r s)

end Cryptix.CertiAkita.QuadDot
