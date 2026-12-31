import CryptixProofs.CertiAkita.JointOracle

/-!
# Composing bounds across the two oracle domains

Only the two sampled functions are independent. Each conditional
experiment keeps both query registers and measures the same prover
output as the joint experiment.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom.Joint

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Z Y W : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]
  [DecidableEq X] [DecidableEq Z]
  (A : Joint X Z Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (P R S : W → (X → Y) → (Z → Y) → Prop)

theorem probability₂_mono (imp : ∀ w H G, P w H G → R w H G) :
    A.probability₂ op Q P ≤ A.probability₂ op Q R := by
  unfold probability₂ probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun G _ => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => ?_
  apply measProb_mono
  exact fun s => imp s.2.2.2.2 H G

/-- Split the work-register event without a disjointness or independence
assumption on its two causes. -/
theorem probability₂_split (imp : ∀ w H G, P w H G → R w H G ∨ S w H G) :
    A.probability₂ op Q P ≤ A.probability₂ op Q R + A.probability₂ op Q S := by
  unfold probability₂
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun G _ =>
    probability_split (A.left op G) op Q _ _ _ (fun w H => imp w.2.2 H G)

private theorem average_le {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ)
    {b : ℝ} (each : ∀ t, f t ≤ b) :
    (1 / (Fintype.card T : ℝ)) * ∑ t, f t ≤ b := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => each t))
    (by positivity : 0 ≤ 1 / (Fintype.card T : ℝ))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

variable [Nonempty Y]

/-- Lift a bound on the prefix experiment for every terminal oracle. -/
theorem left_bound {b : ℝ}
    (each : ∀ G, probability (A.left op G) op Q (fun w H => P w.2.2 H G) ≤ b) :
    A.probability₂ op Q P ≤ b :=
  average_le _ each

/-- Lift a bound on the terminal experiment for every prefix oracle. -/
theorem right_bound {b : ℝ}
    (each : ∀ H, probability (A.right op Q H) op Q (fun w G => P w.2.2 H G) ≤ b) :
    A.probability₂ op Q P ≤ b := by
  rw [A.exchange op Q P]
  exact average_le _ each

end Cryptix.CertiAkita.Qrom.Joint
