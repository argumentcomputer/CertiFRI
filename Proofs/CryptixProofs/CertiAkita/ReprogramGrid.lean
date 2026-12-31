import CryptixProofs.CertiAkita.ReprogramScope
import CryptixProofs.CertiAkita.CubeExtraction

/-!
# Joint grid extraction at an eligible measured APQ2 statement

The original tagged experiment chooses its statement and all bytes
after Q queries. The right-hand game measures the address before
receiving its challenge. Successful extraction uses all nine selected
responses from one coherent history, with no assumption of independent
copies of the state. The large quantitative loss is explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open OuterGkr Quantum.Track.Adaptive Fp128
open scoped Classical

variable {W : Type} [Fintype W]
  (scope : Public.Statement → Prop) (s : Setup)
  (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

def extracted : Statistic W := fun x U ψ => Cube.report s x.2 U ψ (fun c u z =>
  ∃ g, Cube.extract s c u z = some (.inl g) ∧ commit s g = x.1.cm ∧
    x.2.1.value = eval x.2.1.point.coords (packed 9 (asTrace g)))

def rejected : Statistic W := fun x => Cube.recode s x.2
def conflict : Statistic W := fun x => Cube.matrix s x.2

def score (f : Statistic W) := mean context frame A Q (restrict scope f)

theorem score_bounds :
    0 ≤ score scope context frame A Q (shotStat s) ∧
      score scope context frame A Q (shotStat s) ≤ 1 := by
  apply mean_bounds
  intro x U ψ unit
  rw [restrict]
  split
  · exact (probabilities s x.2 U ψ unit).1
  · norm_num

theorem score_split :
    score scope context frame A Q (retained s) =
      score scope context frame A Q (extracted s) + score scope context frame A Q (rejected s) +
      score scope context frame A Q (conflict s) := by
  unfold score
  rw [←mean_add,←mean_add]
  refine congrArg (mean context frame A Q) ?_
  funext x U ψ
  by_cases h : eligible scope x
  · simp only [restrict,ite_eq_left h,retained,extracted,rejected,conflict,h.2,
      Cube.recorded_split,Cube.opens_eq]
  · simp only [restrict,ite_eq_right h,add_zero]

def charge :=
  score scope context frame A Q (extracted s) + score scope context frame A Q (rejected s) +
    score scope context frame A Q (conflict s) + 3280 * score scope context frame A Q (disturbance s) +
    (8/2^128) * score scope context frame A Q (shotStat s)

theorem grid_lower :
    score scope context frame A Q (shotStat s) ^ 6561 ≤ charge scope s context frame A Q := by
  have pos : ∀ x U ψ, ‖ψ‖^2 = 1 → 0 ≤ restrict scope (shotStat (W := W) s) x U ψ := by
    intro x U ψ unit
    rw [restrict]
    split
    · exact (probabilities s x.2 U ψ unit).1.1
    · exact le_rfl
  have e := mean_power context frame A Q _ pos 8
  have step : ∀ x U ψ, ‖ψ‖^2 = 1 →
      (restrict scope (shotStat (W := W) s) x U ψ)^(3^8) ≤
        restrict scope (retained s) x U ψ + 3280 * restrict scope (disturbance s) x U ψ +
          (8/2^128) * restrict scope (shotStat s) x U ψ := by
    intro x U ψ unit
    by_cases h : eligible scope x
    · simp only [restrict,ite_eq_left h]
      rw [show ∀ p : ℝ, (8/2^128)*p = 8*p/2^128 from fun p => by ring]
      exact Cube.extraction s x.2 U ψ unit
    · simp only [restrict,ite_eq_right h,zero_pow (show 3^8 ≠ 0 by decide),mul_zero,
        add_zero,le_refl]
  have m := mean_mono context frame A Q _ _ step
  rw [mean_add,mean_add,mean_scale,mean_scale] at m
  rw [charge,←score_split]
  exact e.trans m

theorem fs_to_grid (target : ∀ w H, extra w H → scope (label (frame w))) :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ^ 6561 ≤
      loss Q ^ 6561 * charge scope s context frame A Q := by
  have h := (Odd.strictMono_pow (show Odd 6561 by decide)).monotone
    (scoped_shot scope s context frame extra target A Q)
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (grid_lower scope s context frame A Q)
    (pow_nonneg (by unfold loss; positivity) _))

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
