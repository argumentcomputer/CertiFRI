import CryptixProofs.CertiAkita.LinkMaskColors

/-!
# Averaging a color predicate after a quantum measurement

The same final amplitude appears under every color in this average.
The marker may depend on the complete oracle and the measured output.
The only counting condition is pointwise on successful outcomes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


variable {D S : Type} [Fintype D] [Fintype S]

theorem measurement_mass (P : S → Prop) (event : D → S → Prop)
    (many : ∀ s, P s → Plenty (fun d => event d s)) (ψ : QState S) :
    (Fintype.card D : ℝ) * measProb P ψ ≤ 128 * ∑ d : D, measProb (event d) ψ := by
  unfold measProb sqNorm
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have term (d : D) : ‖proj (event d) ψ s‖^2 = if event d s then ‖ψ s‖^2 else 0 := by
    by_cases h : event d s <;> simp [proj,h]
  simp_rw [term]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  by_cases h : P s
  · rw [proj,ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (many s h).mass (sq_nonneg _)
  · rw [proj,ite_eq_right h,norm_zero]
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W]

theorem probability_mass (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) (event : D → W → (X → Y) → Prop)
    (many : ∀ w H, P w H → Plenty (fun d => event d w H)) :
    (Fintype.card D : ℝ) * probability A op Q P ≤
      128 * ∑ d : D, probability A op Q (event d) := by
  unfold probability
  rw [← Finset.mul_sum,mul_left_comm (Fintype.card D : ℝ) (1 / _) _,
    mul_left_comm (128 : ℝ) (1 / _) _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  exact measurement_mass (fun s : X × Y × W => P s.2.2 H)
    (fun d s => event d s.2.2 H) (fun s => many s.2.2 H) _

theorem probability_average [Nonempty D]
    (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) (event : D → W → (X → Y) → Prop) (B : ℝ)
    (many : ∀ w H, P w H → Plenty (fun d => event d w H))
    (each : ∀ d, probability A op Q (event d) ≤ B) :
    probability A op Q P ≤ 128 * B := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := D)) :
    0 < (Fintype.card D : ℝ))
  refine (probability_mass A op Q P event many).trans ?_
  calc
    _ ≤ 128 * ∑ _ : D, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => each d) (by norm_num)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]

end Cryptix.CertiAkita.Qrom.Chain
