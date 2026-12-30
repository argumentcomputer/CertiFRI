import CryptixProofs.CertiAkita.Success

/-!
# Quantum recording bounds on an arbitrary challenge tape

Fix any ordered, nonempty tape. Each test is run on the previous
unnormalized accepting branch. The reference failure probability for each
position is evaluated on the original state. Repeated challenges are
allowed. No distribution or independence of the tape is assumed.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Strategy

open scoped Classical

variable {S C A : Type} [Fintype S] {n : ℕ}
  (U : Strategy S C A) (V : C → A → Prop) (cs : Fin (n+1) → C) (x : State S)

/-- Coherent acceptance lower bound before charging for recording answers. -/
def tapeBase : ℝ := 1 - 4 * ∑ i, (1 - ‖U.accept V (cs i) x‖ ^ 2)

theorem tapeBase_le (hx : ‖x‖ ^ 2 = 1) :
    U.tapeBase V cs x ≤ ‖U.coherent V (List.ofFn cs) x‖ ^ 2 := by
  have h := union_bound (U.accept V) (U.accept_orthogonal V) x (List.ofFn cs)
  simp only [hx, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    residual_sq _ (U.accept_orthogonal V)] at h
  exact sub_le_comm.mp h

/-- Equivalently the failure term uses the acceptance probability at a
uniformly chosen position, counting repeated positions separately. -/
theorem tapeBase_uniform_position :
    U.tapeBase V cs x =
      1 - 4 * (n + 1 : ℝ) *
        (1 - (∑ i, ‖U.accept V (cs i) x‖ ^ 2) / (n + 1 : ℝ)) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [tapeBase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc, mul_sub (n + 1 : ℝ) 1, mul_one, mul_div_cancel₀ _ hn]

variable [Fintype A]

/-- An answer-count bound with an explicit bound on the number of valid
answers. The last recorded answer does not incur a multiplicity factor. -/
theorem tape_multiplicity (hx : ‖x‖ ^ 2 = 1) {M : ℕ} (h : Multiplicity V M) :
    U.tapeBase V cs x ≤ (M : ℝ)^n * U.mass V cs x :=
  (U.tapeBase_le V cs x hx).trans (U.coherent_le_mass V h cs x)

/-- A generic bound using the full answer alphabet. -/
theorem tape_count [Nonempty A] (hx : ‖x‖ ^ 2 = 1) :
    U.tapeBase V cs x / (Fintype.card A : ℝ)^n ≤ U.mass V cs x := by
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (pow_pos hp _), mul_comm (U.mass V cs x)]
  exact U.tape_multiplicity V cs x hx (all_labels V)

/-- Change in success from additionally recording the answer at position k. -/
def tapeGap (k : ℕ) : ℝ := |U.hybrid V k cs x - U.hybrid V (k+1) cs x|

/-- Charge the operational readout gaps before the last measurement. -/
theorem tape_hybrid (hx : ‖x‖ ^ 2 = 1) :
    U.tapeBase V cs x ≤ U.mass V cs x + ∑ k ∈ Finset.range n, U.tapeGap V cs x k := by
  have h : ∀ m, U.hybrid V 0 cs x ≤ U.hybrid V m cs x +
      ∑ k ∈ Finset.range m, U.tapeGap V cs x k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hg : U.hybrid V m cs x - U.hybrid V (m+1) cs x ≤ U.tapeGap V cs x m :=
        le_abs_self _
      linarith only [ih, hg]
  have ht := h n
  rw [hybrid_start, hybrid_end] at ht
  exact (U.tapeBase_le V cs x hx).trans ht

/-- Covering every valid history with two events suffices. A history
belonging to both events is counted twice on the right. -/
theorem event_split_le (g b : (Fin (n+1) → A) → Prop)
    (h : ∀ a, (∀ i, V (cs i) (a i)) → g a ∨ b a) :
    U.mass V cs x ≤ U.event V cs x g + U.event V cs x b := by
  unfold mass event
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : U.path V cs a x = 0
  · simp [ha]
  rcases h a (U.path_valid V cs a x ha) with hg | hb
  · rw [ite_eq_left hg]
    exact le_add_of_nonneg_right (by split <;> positivity)
  · rw [ite_eq_left hb]
    exact le_add_of_nonneg_left (by split <;> positivity)

end Cryptix.CertiAkita.Quantum.Strategy
