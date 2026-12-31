import CryptixProofs.CertiAkita.CubeFresh

/-!
# Recording the 3,281 responses

Reject a repeated direct neighbor before any circuit operation. On
the remaining tapes a single readout comparison, averaged over the
3,280 positions before the last one, accounts for the exact signed
loss between coherent and recorded acceptance. The difference is
an explicit experimental term.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

open OuterAir
open FirstFold (Setup)

private theorem avg_sub {T : Type} [Fintype T] (f g : T → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  rw [avg,avg,avg,Finset.sum_sub_distrib,sub_div]

private theorem avg_mul {T : Type} [Fintype T] (w : ℝ) (f : T → ℝ) :
    avg (fun a => w * f a) = w * avg f := by
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

def recorded := avg fun c => avg fun u : Coins axes =>
  if Fresh axes c u then U.mass (check s t) (tape c u) x else 0

def readGame (read : Bool) := avg fun c => avg fun u : Coins axes =>
  if Fresh axes c u then U.oneReadout (check s t) (tape c u) x read else 0

def advantage := |readGame s t U x false - readGame s t U x true|

attribute [local irreducible] Strategy.mass Strategy.oneReadout Strategy.coherent tape
  Fresh half

theorem readout_identity :
    retained s t U x = recorded s t U x +
      3280 * (readGame s t U x false - readGame s t U x true) := by
  unfold retained recorded readGame
  rw [←avg_sub,←avg_mul,←avg_add]
  apply congrArg avg
  funext c
  rw [←avg_sub,←avg_mul,←avg_add]
  apply congrArg avg
  funext u
  split
  · have h := U.oneReadout_difference (check s t) (tape c u) x
    rw [tape_eq,Nat.cast_ofNat] at h
    exact sub_eq_iff_eq_add'.mp h
  · simp only [sub_zero,mul_zero,add_zero]

theorem signed (unit : ‖x‖^2 = 1) :
    (oneShot s t U x)^6561 ≤ recorded s t U x +
      3280 * (readGame s t U x false - readGame s t U x true) +
      8 * oneShot s t U x / 2^128 := by
  rw [←readout_identity]
  exact (coherent_eight s t U x unit).trans (repeat_bound s t U x)

theorem extraction (unit : ‖x‖^2 = 1) :
    (oneShot s t U x)^6561 ≤ recorded s t U x +
      3280 * advantage s t U x + 8 * oneShot s t U x / 2^128 :=
  (signed s t U x unit).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))) le_rfl)

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
