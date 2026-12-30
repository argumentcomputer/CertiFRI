import CryptixProofs.CertiAkita.Recording

/-!
# The cost of recording accepted answers

The first bound follows unconditionally from Cauchy–Schwarz with the
number of possible accepting answers. The last measurement is free.
The second result accounts for each recording step in a hybrid argument,
so a future collapsing proof can bound those terms individually.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Strategy

open scoped Classical

variable {S C A : Type} [Fintype S] [Fintype A]
  (U : Strategy S C A) (V : C → A → Prop)

/-- An upper bound on the number of possible recorded labels for each
challenge. Counting the full answer alphabet always suffices. -/
def Multiplicity (M : ℕ) : Prop :=
  ∀ c, (Finset.univ.filter (V c)).card ≤ M

theorem all_labels : Multiplicity V (Fintype.card A) := fun _ =>
  Finset.card_le_univ _

omit [Fintype A] in
private theorem sum_sq (s : Finset A) (v : A → State S) :
    ‖∑ a ∈ s, v a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2) ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => ‖v a‖)

/-- Split the first test into its recorded branches. Allow an arbitrary
sequence of further coherent tests on the resulting residual state. -/
theorem split_bound {M : ℕ} (h : Multiplicity V M) (c : C) (cs : List C) (x : State S) :
    ‖U.coherent V cs (U.accept V c x)‖ ^ 2 ≤
      (M : ℝ) * ∑ a, ‖U.coherent V cs (U.record V c a x)‖ ^ 2 := by
  let s := Finset.univ.filter (V c)
  let v := fun a => U.coherent V cs (U.record V c a x)
  have hs : (∑ a ∈ s, v a) = U.coherent V cs (U.accept V c x) := by
    rw [← U.record_sum V c x, coherent_sum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    have hv : ¬V c a := fun e => hn (Finset.mem_filter.mpr ⟨ha,e⟩)
    unfold v
    rw [record_reject _ _ _ _ _ hv, coherent_zero]
  rw [← hs]
  refine le_trans (sum_sq s v) ?_
  exact mul_le_mul (Nat.cast_le.mpr (h c))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Nat.cast_nonneg M)

/-- A length n+1 sequence costs at most n multiplicity factors, even for
arbitrary quantum response circuits and a single input state. -/
theorem coherent_le_mass {M : ℕ} (h : Multiplicity V M)
    {n : ℕ} (c : Fin (n+1) → C) (x : State S) :
    ‖U.coherent V (List.ofFn c) x‖ ^ 2 ≤ (M : ℝ)^n * U.mass V c x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul, mass_one, List.ofFn_succ, List.ofFn_zero]
    exact le_rfl
  | succ n ih =>
    rw [List.ofFn_succ, mass_succ, pow_succ' (M : ℝ) n, mul_assoc, Finset.mul_sum]
    refine le_trans (U.split_bound V h (c 0) (List.ofFn fun i : Fin (n+1) => c i.succ) x) ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih _ _)
      (Nat.cast_nonneg _)

/-- Measure the answers to the first k challenges. Subsequently test
only the acceptance bit. In each case uncompute after the measurement. -/
def hybrid : {n : ℕ} → ℕ → (Fin n → C) → State S → ℝ
  | 0, _, _, x => ‖x‖ ^ 2
  | _+1, 0, c, x => ‖U.coherent V (List.ofFn c) x‖ ^ 2
  | n+1, k+1, c, x =>
    ∑ a, hybrid k (fun i : Fin n => c i.succ) (U.record V (c 0) a x)

theorem hybrid_start {n : ℕ} (c : Fin n → C) (x : State S) :
    U.hybrid V 0 c x = ‖U.coherent V (List.ofFn c) x‖ ^ 2 := by
  cases n with
  | zero => rw [List.ofFn_zero]; rfl
  | succ => rfl

/-- The last answer can be read without affecting the success event. -/
theorem hybrid_end {n : ℕ} (c : Fin (n+1) → C) (x : State S) :
    U.hybrid V n c x = U.mass V c x := by
  induction n generalizing x with
  | zero =>
    rw [hybrid_start, List.ofFn_succ, List.ofFn_zero, mass_one]
    rfl
  | succ n ih =>
    rw [hybrid, mass_succ]
    exact Finset.sum_congr rfl fun a _ => ih _ _

end Cryptix.CertiAkita.Quantum.Strategy
