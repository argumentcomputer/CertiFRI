import CryptixProofs.CertiAkita.ChallengeChain
import CryptixProofs.CertiAkita.ReadoutLoss

/-!
# A single-state quantum experiment for one Akita challenge vector

Sample one uniform starting vector and visit its successive sign flips.
Use one forward response circuit and one inverse at each of the B+1
steps. This file bounds joint success both with an explicit answer-count
loss and, separately, in terms of changes to the experiment when
individual answers are recorded.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum

open FoldExtract

variable {q : ℕ} (p : Params q)

def average (f : Challenge p → ℝ) :=
  (∑ c, f c) / (Fintype.card (Challenge p) : ℝ)

private theorem count_pos : (0 : ℝ) < Fintype.card (Challenge p) := by
  rw [challenge_card]
  positivity

theorem average_mono {f g : Challenge p → ℝ} (h : ∀ c, f c ≤ g c) :
    average p f ≤ average p g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun c _ => h c)) (count_pos p).le

@[simp] theorem average_const (t : ℝ) : average p (fun _ => t) = t := by
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (count_pos p).ne'

theorem average_add (f g : Challenge p → ℝ) :
    average p (fun c => f c + g c) = average p f + average p g := by
  rw [average, average, average, Finset.sum_add_distrib, add_div]

variable {S A : Type} [Fintype S] (U : Strategy S (Challenge p) A)
  (V : Challenge p → A → Prop) (x : State S)

/-- One fresh challenge, prior to any measurements. -/
def success := average p (fun c => ‖U.accept V c x‖ ^ 2)

def allBits := average p (fun c => ‖U.coherent V (List.ofFn (chain p c)) x‖ ^ 2)

/-- Lower bound for the coherent run, useful for high one-shot acceptance. -/
def baseline := 1 - 4 * (p.count + 1 : ℝ) * (1 - success p U V x)

theorem baseline_le (hx : ‖x‖ ^ 2 = 1) :
    baseline p U V x ≤ allBits p U V x := by
  have h := chain_union_bound p (U.accept V) (U.accept_orthogonal V) x hx
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  unfold baseline success allBits average Strategy.coherent
  rw [le_div_iff₀ (count_pos p)]
  convert h using 1
  rw [sub_mul, one_mul, mul_assoc _ (1 - _), sub_mul, one_mul,
    div_mul_cancel₀ _ (count_pos p).ne']

variable [Fintype A]

/-- All accepting responses are recorded and kept by the extractor. -/
def allAnswers := average p (fun c => U.mass V (chain p c) x)

/-- Successful extraction with a property of the resulting transcript. -/
def probability (ok : Challenge p → (Fin (p.count+1) → A) → Prop) :=
  average p (fun c => U.event V (chain p c) x (ok c))

theorem probability_eq (ok : Challenge p → (Fin (p.count+1) → A) → Prop)
    (valid : ∀ c a, (∀ i, V (chain p c i) (a i)) → ok c a) :
    probability p U V x ok = allAnswers p U V x := by
  unfold probability allAnswers
  exact congrArg (average p) (funext fun c =>
    U.event_eq_mass V (chain p c) x (ok c) (valid c))

theorem allAnswers_bounds (hx : ‖x‖ ^ 2 = 1) :
    0 ≤ allAnswers p U V x ∧ allAnswers p U V x ≤ 1 := by
  unfold allAnswers
  constructor
  · rw [← average_const p 0]
    exact average_mono p (fun _ => U.mass_nonneg _ _ _)
  · rw [← average_const p 1]
    exact average_mono p (fun _ => (U.mass_le _ _ _).trans_eq hx)

/-- This inequality assumes no collapsing or response uniqueness. Use
`Strategy.all_labels` for a bound with no predicate on the answer count. -/
theorem count_bound (hx : ‖x‖ ^ 2 = 1) {M : ℕ} (h : Strategy.Multiplicity V M) :
    baseline p U V x ≤ (M : ℝ)^p.count * allAnswers p U V x := by
  refine (baseline_le p U V x hx).trans ?_
  unfold allBits allAnswers average
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun c _ => U.coherent_le_mass V h (chain p c) x) (count_pos p).le

/-- Experiment in which the first k answers are read. The remaining
operations measure just their acceptance bits. -/
def experiment (k : ℕ) := average p (fun c => U.hybrid V k (chain p c) x)

/-- One concrete distinguishing experiment for response measurement.
The prefix distribution and the remaining tests are the same in both
games. A bound for another game must be transferred to this one. -/
def readGap (k : ℕ) := |experiment p U V x k - experiment p U V x (k+1)|

/-- The total recording loss is controlled by the explicit single-step
games. No loss is charged for the final answer. -/
theorem hybrid_bound (hx : ‖x‖ ^ 2 = 1) :
    baseline p U V x ≤ allAnswers p U V x +
      ∑ k ∈ Finset.range p.count, readGap p U V x k := by
  have h : ∀ n, experiment p U V x 0 ≤ experiment p U V x n +
      ∑ k ∈ Finset.range n, readGap p U V x k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hb : experiment p U V x n - experiment p U V x (n+1) ≤ readGap p U V x n :=
        le_abs_self _
      linarith only [ih, hb]
  have ht := h p.count
  simp only [experiment, Strategy.hybrid_start, Strategy.hybrid_end] at ht
  exact (baseline_le p U V x hx).trans ht

end Cryptix.CertiAkita.Quantum
