import CryptixProofs.CertiAkita.DirectControlWaitExpansion

/-!
# Marginalizing retained replies in the retry recurrence

Each lane has one common miss weight and a separate take weight
for each possible reply. Summing over complete retained families
replaces each take weight by its lane sum. No positivity condition
is needed for this algebraic identity.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Shallow.ShellAdvantage.Shared (Delays count)

theorem wait_exact {m : ℕ} (miss take : Fin m → ℝ) :
    wait miss take m = ∏ i, take i := by
  induction m with
  | zero => simp [wait_zero]
  | succ m ih =>
    rw [wait_step,wait_short miss take (Nat.lt_succ_self _),mul_zero,zero_add,
      ih,Fin.prod_univ_succ]

theorem wait_nonneg {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ)
    (nm : ∀ i, 0 ≤ miss i) (nt : ∀ i, 0 ≤ take i) :
    0 ≤ wait miss take R := by
  rw [wait_eq]
  refine Finset.sum_nonneg fun t _ => ?_
  split
  · exact Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg (nm i) _) (nt i)
  · exact le_rfl

theorem wait_le_one {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ)
    (nm : ∀ i, 0 ≤ miss i) (nt : ∀ i, 0 ≤ take i)
    (joint : ∀ i, miss i + take i ≤ 1) : wait miss take R ≤ 1 := by
  induction R generalizing m with
  | zero =>
    cases m with
    | zero => exact (wait_zero ..).le
    | succ m => rw [wait_empty]; exact zero_le_one
  | succ R ih =>
    cases m with
    | zero => exact (wait_zero ..).le
    | succ m =>
      rw [wait_step]
      refine le_trans ?_ (joint 0)
      exact add_le_add (mul_le_of_le_one_right (nm 0) (ih miss take nm nt joint))
        (mul_le_of_le_one_right (nt 0) (ih _ _ (fun i => nm i.succ)
          (fun i => nt i.succ) (fun i => joint i.succ)))

theorem wait_within {m : ℕ} (rate : Fin m → ℝ) (R : ℕ) :
    wait (fun i => 1-rate i) rate R = Shallow.ShellAdvantage.Shared.within R rate :=
  wait_eq _ _ R

theorem wait_marginal {m : ℕ} {α : Type} [Fintype α]
    (miss : Fin m → ℝ) (take : Fin m → α → ℝ) (R : ℕ) :
    (∑ z : Fin m → α, wait miss (fun i => take i (z i)) R) =
      wait miss (fun i => ∑ x, take i x) R := by
  simp only [wait_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases fit : count t ≤ R
  · simp only [ite_eq_left fit,Finset.mul_sum]
    exact (Fintype.prod_sum (κ := fun _ : Fin m => α)
      (fun i x => miss i ^ (t i).val * take i x)).symm
  · simp only [ite_eq_right fit,Finset.sum_const_zero]

end Cryptix.CertiAkita.Direct.Control
