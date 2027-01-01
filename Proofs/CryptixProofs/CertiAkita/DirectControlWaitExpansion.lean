import CryptixProofs.CertiAkita.DirectControlWaitStep

/-!
# Expanding the retry recurrence into all permitted delays

Keep the delay alphabet fixed while inducting on the remaining
attempt budget. Dropping the last possible first delay in a miss
step is justified by its positive overrun. This works also for
zero lanes and zero budget.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Shallow.ShellAdvantage.Shared (Delays count)

namespace Expansion

theorem no_lanes (miss take : Fin 0 → ℝ) (cap R : ℕ) : box miss take cap R = 1 := by
  simp [box,term,count,Delays]

theorem no_attempts {m : ℕ} (miss take : Fin (m+1) → ℝ) (cap : ℕ) :
    box miss take cap 0 = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  have late : ¬count t ≤ 0 := by
    rw [count,Fin.sum_univ_succ]
    omega
  rw [term,ite_eq_right late]

theorem expand {m : ℕ} (miss take : Fin m → ℝ) (cap R : ℕ) (fit : R ≤ cap) :
    wait miss take R = box miss take cap R := by
  induction R generalizing m with
  | zero =>
    cases m with
    | zero => rw [wait_zero,no_lanes]
    | succ m => rw [wait_empty,no_attempts]
  | succ R ih =>
    cases m with
    | zero => rw [wait_zero,no_lanes]
    | succ m =>
      cases cap with
      | zero => omega
      | succ cap =>
        have room : R ≤ cap+1 := by omega
        rw [wait_step,step miss take (Nat.le_of_succ_le_succ fit),ih miss take room,ih _ _ room]

end Expansion

theorem wait_eq {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ) :
    wait miss take R =
      ∑ t : Delays m R, if count t ≤ R then ∏ i, ((miss i)^(t i).val * take i) else 0 :=
  Expansion.expand miss take R R le_rfl

theorem wait_short {m R : ℕ} (miss take : Fin m → ℝ) (short : R < m) :
    wait miss take R = 0 := by
  rw [wait_eq]
  refine Finset.sum_eq_zero fun t _ => ?_
  have minCount : m ≤ count t := by
    have one : (∑ _i : Fin m, (1:ℕ)) = m := by simp
    exact one.symm.le.trans (Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le (t i).val))
  exact ite_eq_right (not_le.mpr (short.trans_le minCount))

end Cryptix.CertiAkita.Direct.Control
