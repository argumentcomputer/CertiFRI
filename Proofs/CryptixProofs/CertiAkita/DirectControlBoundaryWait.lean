import CryptixProofs.CertiAkita.DirectControlWait

/-!
# Marginal gain from an additional attempt

Use one common delay alphabet to compare adjacent budgets. The
difference consists precisely of the histories finishing on the
new final attempt. At one attempt beyond the minimum a successful
history has either no miss or one miss on a single lane.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Shallow.ShellAdvantage.Shared (count Delays)

variable {m : ℕ} (miss take : Fin m → ℝ)

theorem wait_increment (R : ℕ) :
    wait miss take (R+1) = wait miss take R +
      ∑ t : Delays m (R+1),
        if count t = R+1 then ∏ i, (miss i ^ (t i).val * take i) else 0 := by
  rw [wait_eq,Expansion.expand miss take (R+1) R (Nat.le_succ _),
    Expansion.box,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold Expansion.term
  by_cases eq : count t = R+1
  · rw [ite_eq_left eq,ite_eq_left eq.le,ite_eq_right (by omega),zero_add]
  · rw [ite_eq_right eq,add_zero]
    by_cases fit : count t ≤ R
    · rw [ite_eq_left fit,ite_eq_left (by omega)]
    · rw [ite_eq_right fit,ite_eq_right (by omega)]

theorem wait_mono (nm : ∀ i, 0 ≤ miss i) (nt : ∀ i, 0 ≤ take i) :
    Monotone (wait miss take) := by
  apply monotone_nat_of_le_succ
  intro R
  rw [wait_increment]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun t _ => ite_nonneg
    (Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg (nm i) _) (nt i)) le_rfl

theorem wait_one_extra :
    wait miss take (m+1) = (1 + ∑ i, miss i) * ∏ i, take i := by
  induction m with
  | zero => simp [wait_zero]
  | succ m ih =>
    rw [wait_step,wait_exact,ih,Fin.sum_univ_succ,Fin.prod_univ_succ]
    ring

theorem wait_positive_iff (R : ℕ) (nm : ∀ i, 0 ≤ miss i) (nt : ∀ i, 0 ≤ take i) :
    0 < wait miss take R ↔ m ≤ R ∧ ∀ i, 0 < take i := by
  constructor
  · intro yes
    have enough : m ≤ R := le_of_not_gt fun short => yes.ne' (wait_short miss take short)
    refine ⟨enough,fun i => lt_of_le_of_ne (nt i) ?_⟩
    intro zero
    apply yes.ne'
    rw [wait_eq]
    refine Finset.sum_eq_zero fun t _ => ?_
    split
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← zero,mul_zero])
    · rfl
  · rintro ⟨room,live⟩
    refine lt_of_lt_of_le ?_ (wait_mono miss take nm nt room)
    rw [wait_exact]
    exact Finset.prod_pos fun i _ => live i

theorem waitTable_mono (nm : ∀ i, 0 ≤ miss i) (nt : ∀ i, 0 ≤ take i) :
    Monotone (fun R => (waitTable miss take R).get 0) := by
  simp only [waitTable_eq]
  exact wait_mono miss take nm nt

private theorem finish_at (R m : ℕ) (pos : 0 < m) (fit : m ≤ R+1) :
    ∃ t : Delays m (R+1), count t = R+1 := by
  let i : Fin m := ⟨0,pos⟩
  let t : Delays m (R+1) := fun j =>
    ⟨if j = i then R+1-m else 0,by split <;> omega⟩
  refine ⟨t,?_⟩
  simp only [count,t,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

theorem wait_strict (R : ℕ) (pos : 0 < m) (fit : m ≤ R+1)
    (nm : ∀ i, 0 < miss i) (nt : ∀ i, 0 < take i) :
    wait miss take R < wait miss take (R+1) := by
  obtain ⟨t,atEnd⟩ := finish_at R m pos fit
  rw [wait_increment]
  apply lt_add_of_pos_right
  refine Finset.sum_pos' ?_ ⟨t,Finset.mem_univ _,?_⟩
  · intro u _
    exact ite_nonneg (Finset.prod_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (nm i).le _) (nt i).le) le_rfl
  · rw [ite_eq_left atEnd]
    exact Finset.prod_pos fun i _ => mul_pos (pow_pos (nm i) _) (nt i)

end Cryptix.CertiAkita.Direct.Control
