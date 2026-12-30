import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Sequential yes/no measurements

The accepting branch keeps its unnormalized state. For a normalized input,
the final squared norm is the probability of passing every test in order.
The projections may fail to commute. A complex Hilbert space is handled by
restriction of scalars to the reals. Recording any finer outcome than
acceptance requires a separate disturbance argument.
-/

namespace Cryptix.CertiAkita.Quantum

open scoped InnerProductSpace

variable {H C : Type*}

/-- Apply the accepting projections in the order specified by the list. -/
def sequential (P : C → H → H) (ψ : H) (cs : List C) : H :=
  cs.foldl (fun x c => P c x) ψ

@[simp] theorem sequential_nil (P : C → H → H) (ψ : H) : sequential P ψ [] = ψ := rfl

theorem sequential_cons (P : C → H → H) (ψ : H) (c : C) (cs : List C) :
    sequential P ψ (c :: cs) = sequential P (P c ψ) cs := rfl

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (P : C → H → H) (hP : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

include hP in
/-- Squared mass removed in one measurement. -/
theorem residual_sq (c : C) (x : H) :
    ‖x - P c x‖ ^ 2 = ‖x‖ ^ 2 - ‖P c x‖ ^ 2 := by
  have h := hP c x x
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h
  rw [norm_sub_sq_real]
  linarith only [h]

private theorem four_inner_le (v w : H) :
    4 * inner ℝ v w ≤ 4 * ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := sq_nonneg ‖v + v - w‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_self_eq_norm_sq, inner_add_left] at h
  linarith only [h]

include hP in
private theorem step (ψ x : H) (c : C) :
    ‖x‖ ^ 2 - ‖P c x‖ ^ 2 + 2 * ‖ψ - P c x‖ ^ 2 ≤
      2 * ‖ψ - x‖ ^ 2 + 4 * ‖ψ - P c ψ‖ ^ 2 := by
  have h := four_inner_le (ψ - P c ψ) (x - P c x)
  rw [inner_sub_left, hP c ψ x, sub_zero, inner_sub_right, residual_sq P hP c x] at h
  rw [norm_sub_sq_real ψ (P c x), norm_sub_sq_real ψ x]
  linarith only [h]

include hP in
/-- A bound for a suffix starting at any state `x`. The squared distance
to the fixed reference state telescopes along the accepting branch. -/
theorem sequential_loss (ψ x : H) (cs : List C) :
    ‖x‖ ^ 2 - ‖sequential P x cs‖ ^ 2 + 2 * ‖ψ - sequential P x cs‖ ^ 2 ≤
      2 * ‖ψ - x‖ ^ 2 + 4 * (cs.map fun c => ‖ψ - P c ψ‖ ^ 2).sum := by
  induction cs generalizing x with
  | nil => simp
  | cons c cs ih =>
    rw [sequential_cons, List.map_cons, List.sum_cons]
    linarith only [step P hP ψ x c, ih (P c x)]

include hP in
/-- Quantum union bound. All single-test losses on the right are
evaluated on the same initial state, even when challenges repeat. -/
theorem union_bound (ψ : H) (cs : List C) :
    ‖ψ‖ ^ 2 - ‖sequential P ψ cs‖ ^ 2 ≤
      4 * (cs.map fun c => ‖ψ - P c ψ‖ ^ 2).sum := by
  have h := sequential_loss P hP ψ ψ cs
  rw [sub_self, norm_zero] at h
  linarith only [h, sq_nonneg ‖ψ - sequential P ψ cs‖]

end Cryptix.CertiAkita.Quantum
