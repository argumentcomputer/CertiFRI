import CryptixProofs.CertiAkita.CubeCubic

/-!
# Probability of all coherent tests passing

Each new level cubes the previous guarantee. At eight levels the
exponent is 6561. This lower bound concerns an accepting projection
only. Reading out responses is a separate operation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Seed → H → H)
  (ortho : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

include ortho

theorem mean_zero (x : H) :
    mean P [] x = avg (fun c => ‖P c x‖^2) := by
  unfold mean
  refine congrArg avg (funext fun c => ?_)
  have h (u : Coins []) : energy P [] c u x = ‖P c x‖^2 := projection_sq P ortho c x
  simp only [h,avg_const]

theorem mean_power (ds : List Axis) (x : H) (unit : ‖x‖^2 = 1) :
    (avg (fun c => ‖P c x‖^2))^(3^ds.length : ℕ) ≤ mean P ds x := by
  induction ds with
  | nil => simp [mean_zero P ortho]
  | cons i ds ih =>
    rw [List.length_cons,pow_succ (3 : ℕ) ds.length,pow_mul (avg (fun c => ‖P c x‖^2))]
    have pos : 0 ≤ avg (fun c => ‖P c x‖^2) := le_avg_of_le fun _ => sq_nonneg _
    exact (pow_le_pow_left₀ (pow_nonneg pos _) ih 3).trans (mean_cube P ortho i ds x unit)

theorem mean_success (ds : List Axis) (x : H) :
    mean P ds x = avg fun c => avg fun u : Coins ds => ‖sequential P x (half ds c u)‖^2 :=
  congrArg avg (funext fun c => congrArg avg (funext fun u => half_energy P ortho ds c u x))

end General

open OuterAir
open FirstFold (Setup)

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

def coherent (ds : List Axis) :=
  avg fun c => avg fun u : Coins ds => ‖U.coherent (check s t) (half ds c u) x‖^2

theorem coherent_power (ds : List Axis) (unit : ‖x‖^2 = 1) :
    (oneShot s t U x)^(3^ds.length : ℕ) ≤ coherent s t U x ds :=
  (mean_power (U.accept (check s t)) (U.accept_orthogonal _) ds x unit).trans_eq
    (mean_success _ (U.accept_orthogonal _) ds x)

theorem coherent_eight (unit : ‖x‖^2 = 1) :
    (oneShot s t U x)^6561 ≤ coherent s t U x axes :=
  coherent_power s t U x axes unit

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
