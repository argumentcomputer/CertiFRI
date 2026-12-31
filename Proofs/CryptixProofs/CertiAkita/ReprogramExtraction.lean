import CryptixProofs.CertiAkita.ReprogramMean

/-!
# Quantitative APQ2 measured-ticket extraction

The measured branch retains the challenge-dependent B inputs in the
response. The three losses are the accepted-response readout game,
a failed digit re-encoding, and an actual matrix witness. The linear
nine-probe bound is useful at high interactive acceptance. It cannot
establish negligible knowledge error for a rare accepting branch.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open OuterGkr
open Quantum.Track.Adaptive
open scoped Classical

variable {W : Type} [Fintype W]
  (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

def openStat : Statistic W := fun x => opens s x.2
def readStat : Statistic W := fun x => advantage s x.2
def digitStat : Statistic W := fun x => recode s x.2
def matrixStat : Statistic W := fun x => matrix s x.2

theorem shot_bound :
    0 ≤ mean context frame A Q (shotStat s) ∧ mean context frame A Q (shotStat s) ≤ 1 :=
  mean_bounds _ _ _ _ _ fun x U ψ h => (probabilities s x.2 U ψ h).1

theorem extraction :
    36 * mean context frame A Q (shotStat s) ≤
      35 + mean context frame A Q (openStat s) + 8 * mean context frame A Q (readStat s) +
        mean context frame A Q (digitStat s) + mean context frame A Q (matrixStat s) := by
  have point : ∀ x U ψ, ‖ψ‖^2 = 1 → 36 * shotStat s (W := W) x U ψ ≤
      35 + openStat s x U ψ + 8 * readStat s x U ψ + digitStat s x U ψ + matrixStat s x U ψ := by
    intro x U ψ h
    unfold shotStat openStat readStat digitStat matrixStat
    have branch := Quantum.Track.Adaptive.extraction s x.2 U ψ h
    linarith only [branch]
  have h := mean_mono context frame A Q _ _ point
  simpa only [mean_add,mean_scale,mean_const] using h

/-- This is an inequality between two unconditional experiments.
It requires no prior commitment opening and no positive lower bound
on the prover's acceptance probability. -/
theorem fs_to_tape :
    36 * Qrom.probability A Qrom.xor Q (success s context frame extra) ≤
      loss Q * (35 + mean context frame A Q (openStat s) +
        8 * mean context frame A Q (readStat s) + mean context frame A Q (digitStat s) +
        mean context frame A Q (matrixStat s)) := by
  have nonneg : 0 ≤ loss Q := by unfold loss; positivity
  refine (mul_le_mul_of_nonneg_left (one_shot s context frame extra A Q) (by norm_num :
    (0:ℝ) ≤ 36)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (extraction s context frame A Q) nonneg

/-- Even with all four right-hand events removed, the constant in
this particular transfer exceeds one after division by 36 from 65
queries onward. A tighter low-success argument is necessary. -/
theorem high_success_only (h : 65 ≤ Q) : 36 < loss Q * 35 := by
  have lo : (521:ℝ) ≤ ((8*Q+1:ℕ):ℝ) := by exact_mod_cast (show 521 ≤ 8*Q+1 by omega)
  unfold loss
  calc
    _ < ((521:ℝ)^2 / 2^18) * 35 := by norm_num
    _ ≤ _ := by gcongr

theorem exact_cutoff : 36 < loss Q * 35 ↔ 65 ≤ Q := by
  refine ⟨fun h => ?_,high_success_only Q⟩
  by_contra! small
  have hi : ((8*Q+1:ℕ):ℝ) ≤ 513 := by exact_mod_cast (show 8*Q+1 ≤ 513 by omega)
  apply h.not_ge
  unfold loss
  calc
    _ ≤ ((513:ℝ)^2 / 2^18) * 35 := by gcongr
    _ ≤ _ := by norm_num

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
