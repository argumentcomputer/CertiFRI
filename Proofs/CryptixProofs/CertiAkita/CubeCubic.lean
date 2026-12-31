import CryptixProofs.CertiAkita.CubeOperator
import CryptixProofs.CertiAkita.CubeAverage

/-!
# A cubic gain at every level of the palindrome

Positivity of the middle operator on the residual vector gives a
supporting inequality. The centered cross term is nonnegative on
average by conditional independence. The outer operator need not
commute with the middle operator.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Seed → H → H)
  (ortho : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

def mean (ds : List Axis) (x : H) :=
  avg fun c => avg fun u : Coins ds => energy P ds c u x

/-- The vector y will be the result of the first subtree. -/
theorem supporting (B : H → H) (adj : ∀ a b, inner ℝ a (B b) = inner ℝ (B a) b)
    (pos : ∀ a, 0 ≤ inner ℝ a (B a)) (x y : H) (r : ℝ) :
    2*r * inner ℝ (B x - r • x) (y - r • x) +
      r^2 * inner ℝ x (B x) + (2*r^2) * inner ℝ x y - 2*r^3 * ‖x‖^2 ≤
        inner ℝ y (B y) := by
  have h := pos (y - r • x)
  rw [inner_sub_left,real_inner_smul_left,adj y,adj x,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm x (B y),adj x y,
    real_inner_comm x (B x),real_inner_comm y (B y)] at h
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm x (B x),real_inner_self_eq_norm_sq]
  linarith only [h]

include ortho

theorem mean_step (i : Axis) (ds : List Axis) (x : H) :
    mean P (i :: ds) x = joint i (fun c l d r => energy P ds d r (action P ds c l x)) := by
  rw [joint_step]
  unfold mean
  refine congrArg avg (funext fun c => congrArg avg (funext fun u => ?_))
  obtain ⟨a,l,r⟩ := u
  change inner ℝ x (action P (i :: ds) c (a,l,r) x) = _
  rw [action_step,self_adjoint P ortho]
  rfl

theorem mean_support (i : Axis) (ds : List Axis) (x : H) {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * mean P ds x - 2*r^3 * ‖x‖^2 ≤ mean P (i :: ds) x := by
  let g := fun c u => action P ds c u x - r • x
  let a := fun c u => energy P ds c u x
  have point (c : Seed) (l : Coins ds) (d : Seed) (u : Coins ds) :
      2*r * inner ℝ (g d u) (g c l) + r^2 * a d u +
        (2*r^2) * a c l - 2*r^3 * ‖x‖^2 ≤ energy P ds d u (action P ds c l x) :=
    supporting (action P ds d u) (self_adjoint P ortho ds d u)
      (positive P ortho ds d u) x (action P ds c l x) r
  have h := joint_mono i point
  rw [joint_sub,joint_add,joint_add,joint_mul i (2*r),joint_mul i (r^2),
    joint_mul i (2*r^2),joint_right i a,joint_left i a,joint_const,←mean_step P ortho] at h
  have cross := mul_nonneg (show 0 ≤ 2*r from by positivity) (covariance i g)
  unfold mean at *
  unfold a at h
  linarith only [h,cross]

theorem mean_nonneg (ds : List Axis) (x : H) : 0 ≤ mean P ds x :=
  le_avg_of_le fun c => le_avg_of_le fun u => positive P ortho ds c u x

theorem mean_cube (i : Axis) (ds : List Axis) (x : H) (unit : ‖x‖^2 = 1) :
    (mean P ds x)^3 ≤ mean P (i :: ds) x := by
  have h := mean_support P ortho i ds x (mean_nonneg P ortho ds x)
  rw [unit] at h
  linarith only [h]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
