import CryptixProofs.CertiAkita.ShellAdvantageProduct

/-!
# Averaging the one-shot product bound

For a fixed coordinate the average of acceptance divided by its
one-entry average is at most one. The proof swaps that entry with
an independent uniform value. Acceptance may depend on the whole
table. Zero conditional averages contribute zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (rate)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

theorem avg_ratio (f : (X → Y) → ℝ) (nonneg : ∀ H, 0 ≤ f H)
    (x : X) (g : (X → Y) → ℝ) (cover : ∀ H, fiber f x H ≤ g H) :
    avg (fun H => f H / g H) ≤ 1 := by
  have point (H) : f H / g H ≤ f H / fiber f x H := by
    rcases (nonneg H).eq_or_lt with zero | pos
    · rw [←zero,zero_div,zero_div]
    have inside : 0 < ∑ y : Y, f (Function.update H x y) := by
      have le := Finset.single_le_sum (f := fun y => f (Function.update H x y))
        (fun _ _ => nonneg _) (Finset.mem_univ (H x))
      rw [Function.update_eq_self] at le
      exact pos.trans_le le
    have live : 0 < fiber f x H := div_pos inside (by positivity)
    exact div_le_div_of_nonneg_left (nonneg H) live (cover H)
  let change := fun z : (X → Y) × Y => (Function.update z.1 x z.2,z.1 x)
  have undo : Function.Involutive change := by
    rintro ⟨H,d⟩
    simp [change]
  let e := undo.toPerm
  let ratio := fun z : (X → Y) × Y => f z.1 / fiber f x z.1
  refine (avg_mono point).trans ?_
  calc
    _ = avg ratio := by rw [avg_prod];simp only [ratio,avg_const]
    _ = avg (fun z => ratio (e z)) := by unfold avg;rw [Equiv.sum_comp e ratio]
    _ ≤ 1 := by
      rw [avg_prod]
      refine (avg_mono fun H => ?_).trans (avg_const 1).le
      change avg (fun d => f (Function.update H x d) / fiber f x (Function.update H x d)) ≤ 1
      have same (d : Y) : fiber f x (Function.update H x d) = fiber f x H := by
        simp only [fiber,Function.update_idem]
      simp only [same]
      rw [avg,←Finset.sum_div,div_right_comm]
      change fiber f x H / fiber f x H ≤ 1
      by_cases zero : fiber f x H = 0
      · rw [zero,zero_div];exact zero_le_one
      · rw [div_self zero]

private theorem exchange {I G : Type} [Fintype I] [Fintype G] (f : G → I → ℝ) :
    avg (fun H => ∑ i, f H i) = ∑ i, avg (fun H => f H i) := by
  rw [avg,Finset.sum_comm,Finset.sum_div]
  rfl

private theorem weighted {k m : ℕ} {δ t a : ℝ} (width : m ≤ k)
    (pos : 0 < δ) (ht : 0 < t) (ha : 0 ≤ a ∧ a ≤ 1)
    (c : Fin m → ℝ) (nn : ∀ i, 0 ≤ c i) :
    (k+1:ℝ) * t^k * a ≤ a * (∏ i, c i) +
      ((k+1:ℝ)*t^k*δ + t^(k+1)) * ((k:ℝ) - m + ∑ i, a / (c i + δ)) := by
  have h := mul_le_mul_of_nonneg_right (shifted c nn pos ht width) ha.1
  refine h.trans ?_
  rw [add_mul,mul_comm _ a,mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_mul,Finset.sum_mul]
  refine add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr width)) ha.2) ?_
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [mul_comm,div_eq_mul_inv])

attribute [local irreducible] ShellTicket.rate chance Machine.acceptAt

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W) (v : Site p)

theorem one_site {k : ℕ} (width : (F.rows v).m ≤ k) {t : ℝ} (pos : 0 < t) :
    (k+1:ℝ) * t^k * F.indexed.acceptance v ≤ probability F v 1 +
      ((k+1:ℝ)*t^k*rate + t^(k+1))*k := by
  have ratio (i : Fin (F.rows v).m) :=
    avg_ratio (F.indexed.acceptAt v) (fun H => (F.indexed.accept_bounds v H).1)
      (lane F v i) (fun H => chance F v H i + rate) (fun H => discard F v H i)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => ratio i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at total
  have h := avg_mono fun H => weighted width rate_pos pos (F.indexed.accept_bounds v H)
      (chance F v H) (fun i => (chance_bounds F v H i).1)
  rw [ShellTicket.avg_scale,←Machine.accept_law,avg_add,ShellTicket.avg_scale,
    avg_add,avg_const,exchange] at h
  have eq (H) : obtained F v H 1 = F.indexed.acceptAt v H * ∏ j, chance F v H j := by
    simp only [law,pow_one,sub_sub_cancel]
  simp only [probability,eq]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_))
  · exact (add_le_add le_rfl total).trans_eq (sub_add_cancel _ _)
  · have := rate_pos
    positivity

end Cryptix.CertiAkita.Shallow.ShellAdvantage
