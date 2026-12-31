import CryptixProofs.CertiAkita.CoordinatePair

/-!
# A cubic lower bound for the coherent pair

Expand the nonnegative square of the residual between the sequential
accepting vector and a scaled second accepting vector. Centering the
cross term leaves a nonnegative conditional second moment. The same
scale may be chosen before averaging many postselected branches. No
commutativity of the two projections is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair

open Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace

section RealSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Seed → H → H)
  (ortho : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

include ortho

private theorem component (c : Seed) (x y : H) :
    inner ℝ (P c x) y = inner ℝ (P c x) (P c y) := by
  have h := ortho c x y
  rw [inner_sub_right] at h
  exact sub_eq_zero.mp h

theorem supporting (x : H) (r : ℝ) (c d : Seed) :
    2*r * inner ℝ (P d x - r • x) (P c x - r • x) +
      r^2 * ‖P d x‖^2 + (2*r^2) * ‖P c x‖^2 - 2*r^3 * ‖x‖^2 ≤
        ‖P d (P c x)‖^2 := by
  have h := sq_nonneg ‖r • P d x - P d (P c x)‖
  rw [norm_sub_sq_real,real_inner_smul_left,←component P ortho d,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  have self (j : Seed) : inner ℝ (P j x) x = ‖P j x‖^2 :=
    (component P ortho j x x).trans (real_inner_self_eq_norm_sq _)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    self d,real_inner_comm (P c x) x,self c,real_inner_self_eq_norm_sq]
  linarith only [h]

theorem coherent_lower (i : Fin 8) (x : H) {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * avg (fun c => ‖P c x‖^2) - 2*r^3 * ‖x‖^2 ≤
      pairAvg i (fun c d => ‖P d (P c x)‖^2) := by
  let f := fun c => P c x - r • x
  let a := fun c => ‖P c x‖^2
  have h := mono i (supporting P ortho x r)
  rw [sub,add,add,mul i (2*r),mul i (r^2),mul i (2*r^2),
    second i a,first i a,first i (fun _ => 2*r^3 * ‖x‖^2),avg_const] at h
  have pos := mul_nonneg (show 0 ≤ 2*r from by positivity) (covariance i f)
  unfold f at pos
  unfold a at h
  linarith only [h,pos]

end RealSpace

open OuterAir
open FirstFold (Setup)

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Seed Reply) (x : State S)

def coherent := pairAvg i fun c d => ‖U.accept (check s t) d (U.accept (check s t) c x)‖^2

theorem coherent_branch {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * oneShot s t U x - 2*r^3 * ‖x‖^2 ≤ coherent s t i U x :=
  coherent_lower (U.accept (check s t)) (U.accept_orthogonal _) i x hr

theorem coherent_cube (hx : ‖x‖^2 = 1) :
    (oneShot s t U x)^3 ≤ coherent s t i U x := by
  have h := coherent_branch s t i U x (probabilities s t U x hx).1.1
  rw [hx] at h
  linarith only [h]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair
