import CryptixProofs.CertiAkita.ReprogramExtraction
import CryptixProofs.CertiAkita.CoordinatePairReadout

/-!
# A cubic guarantee for one measured coordinate

Resampling one of the eight words has the same marginal law as the
initial word vector. Charge the actual readout gap and the exact
duplicate mass. The tangent inequality can be averaged over all
measurement slots and selected addresses before choosing its slope.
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
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ) (i : Fin 8)

def twoStat : Statistic W := fun x => Pair.two s x.2 i
def pairGap : Statistic W := fun x => Pair.advantage s x.2 i

theorem pair_tangent {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * mean context frame A Q (shotStat s) ≤
      2*r^3 + mean context frame A Q (pairGap s i) +
        (1/2^128) * mean context frame A Q (shotStat s) +
        mean context frame A Q (twoStat s i) := by
  have point : ∀ x U ψ, ‖ψ‖^2 = 1 →
      3*r^2 * shotStat s (W := W) x U ψ ≤
        2*r^3 + pairGap s i x U ψ + (1/2^128) * shotStat s x U ψ + twoStat s i x U ψ := by
    intro x U ψ h
    have b := Pair.pair_branch s x.2 i U ψ hr
    have read : Pair.readGame s x.2 i U ψ false - Pair.readGame s x.2 i U ψ true ≤
        Pair.advantage s x.2 i U ψ := le_abs_self _
    rw [h,mul_one] at b
    unfold shotStat pairGap twoStat
    linarith only [b,read]
  have h := mean_mono context frame A Q _ _ point
  simpa only [mean_add,mean_scale,mean_const] using h

theorem pair_lower :
    let p := mean context frame A Q (shotStat s)
    p^3 ≤ mean context frame A Q (twoStat s i) + mean context frame A Q (pairGap s i) +
        p / 2^128 := by
  intro p
  have tangent := pair_tangent s context frame A Q i (shot_bound s context frame A Q).1
  change 3*p^2 * p ≤ 2*p^3 + _ + (1/2^128)*p + _ at tangent
  linarith only [tangent]

theorem pair_transfer :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ^ 3 ≤
      loss Q ^ 3 * (mean context frame A Q (twoStat s i) +
        mean context frame A Q (pairGap s i) + mean context frame A Q (shotStat s) / 2^128) := by
  have h := one_shot s context frame extra A Q
  have e := (Odd.strictMono_pow (show Odd 3 by decide)).monotone h
  rw [mul_pow] at e
  exact e.trans (mul_le_mul_of_nonneg_left (pair_lower s context frame A Q i)
    (by unfold loss; positivity))

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
