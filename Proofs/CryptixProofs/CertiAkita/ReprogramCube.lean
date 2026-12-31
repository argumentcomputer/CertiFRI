import CryptixProofs.CertiAkita.ReprogramMoment
import CryptixProofs.CertiAkita.ReprogramExtraction
import CryptixProofs.CertiAkita.CubeReadout

/-!
# Joint eight-coordinate bound for the measured APQ2 branch

This is one joint response history on one measured post-query state.
It avoids the constant rejection term of the nine-probe argument, at
the price of a power of 6561 and 3280 readout comparisons. No numerical
security level follows from this inequality.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open OuterGkr Quantum.Track.Adaptive
open scoped Classical

variable {W : Type} [Fintype W]
  (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

def retained : Statistic W := fun x => Cube.recorded s x.2
def disturbance : Statistic W := fun x => Cube.advantage s x.2

def jointBound :=
  mean context frame A Q (retained s) + 3280 * mean context frame A Q (disturbance s) +
    (8/2^128) * mean context frame A Q (shotStat s)

theorem measured_cube :
    mean context frame A Q (shotStat s) ^ 6561 ≤ jointBound s context frame A Q := by
  have h := mean_power context frame A Q (shotStat s)
    (fun x U v hv => (probabilities s x.2 U v hv).1.1) 8
  have each : ∀ x U v, ‖v‖^2 = 1 →
      (shotStat (W := W) s x U v)^(3^8) ≤
        retained s x U v + 3280 * disturbance s x U v + (8/2^128) * shotStat s x U v := by
    intro x U v unit
    have eq (p : ℝ) : (8/2^128) * p = 8*p/2^128 := by ring
    rw [eq]
    exact Cube.extraction s x.2 U v unit
  have step := mean_mono context frame A Q _ _ each
  rw [mean_add,mean_add,mean_scale,mean_scale] at step
  exact h.trans step

theorem fs_to_cube :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ^ 6561 ≤
      loss Q ^ 6561 * jointBound s context frame A Q := by
  have mono := (Odd.strictMono_pow (show Odd 6561 by decide)).monotone
    (one_shot s context frame extra A Q)
  rw [mul_pow] at mono
  exact mono.trans (mul_le_mul_of_nonneg_left (measured_cube s context frame A Q)
    (pow_nonneg (by unfold loss; positivity) _))

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
