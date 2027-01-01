import CryptixProofs.CertiAkita.DirectExtractRepeatLaw

/-!
# Charge only the active address fibers

An eligible site need not be live for every function table. For each
site and each address, count the fraction of tables at which some
replacement can lead to positive acceptance at that site. This is
an exact observable of the probability law, not a free independence
hypothesis on the prover's output.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared

open ShellJoint
open ShellTicket (rate)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical


variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

def occupation (f : (X → Y) → ℝ) (x : X) (H : X → Y) : ℝ :=
  if fiber f x H = 0 then 0 else 1

/-- Average by swapping the table's x-entry with an independent answer. -/
theorem average_fiber (f : (X → Y) → ℝ) (x : X) :
    avg (fiber f x) = avg f := by
  let exchange := fun z : (X → Y) × Y => (Function.update z.1 x z.2,z.1 x)
  have undo : Function.Involutive exchange := by
    rintro ⟨H,d⟩
    simp [exchange]
  let e := undo.toPerm
  let value := fun z : (X → Y) × Y => f z.1
  have swapped : avg (fun z => value (e z)) = avg value := by
    unfold avg
    rw [Equiv.sum_comp e value]
  rw [avg_prod,avg_prod] at swapped
  simp only [value,avg_const] at swapped
  exact swapped

theorem local_ratio (f : (X → Y) → ℝ) (nf : ∀ H, 0 ≤ f H)
    (x : X) (g : (X → Y) → ℝ) (cover : ∀ H, fiber f x H ≤ g H) :
    avg (fun H => f H/g H) ≤ avg (occupation f x) := by
  have point (H) : f H / g H ≤ f H / fiber f x H := by
    rcases (nf H).eq_or_lt with zero | pos
    · rw [←zero,zero_div,zero_div]
    have inside : 0 < ∑ y : Y, f (Function.update H x y) := by
      have le := Finset.single_le_sum (f := fun y => f (Function.update H x y))
        (fun _ _ => nf _) (Finset.mem_univ (H x))
      rw [Function.update_eq_self] at le
      exact pos.trans_le le
    have live : 0 < fiber f x H := div_pos inside (by positivity)
    exact div_le_div_of_nonneg_left (nf H) live (cover H)
  refine (avg_mono point).trans_eq ?_
  rw [← average_fiber (fun H => f H / fiber f x H) x]
  refine congrArg avg (funext fun H => ?_)
  have same (d : Y) : fiber f x (Function.update H x d) = fiber f x H := by
    simp [fiber,Function.update_idem]
  change avg (fun d => f (Function.update H x d)/fiber f x (Function.update H x d)) = _
  simp only [same]
  rw [avg,←Finset.sum_div,div_right_comm]
  change fiber f x H / fiber f x H = occupation f x H
  by_cases zero : fiber f x H = 0
  · rw [occupation,zero,zero_div,ite_eq_left rfl]
  · rw [occupation,div_self zero,ite_eq_right zero]

variable {m : ℕ}

def exposure (f : (X → Y) → ℝ) (keys : Fin m → X) :=
  ∑ i, avg (occupation f (keys i))

theorem exposure_le (f : (X → Y) → ℝ) (keys : Fin m → X) :
    exposure f keys ≤ m := by
  have each (i) : avg (occupation f (keys i)) ≤ 1 := by
    refine (avg_mono ?_).trans (avg_const 1).le
    intro H
    unfold occupation
    split <;> norm_num
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  simpa only [exposure,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using h

omit [Fintype X] in
theorem inactive {f : (X → Y) → ℝ} {x : X} {H : X → Y}
    (empty : ∀ d, f (Function.update H x d) = 0) : occupation f x H = 0 := by
  rw [occupation,fiber]
  simp only [empty,avg_const,ite_true]

theorem exchange_sum {I G : Type} [Fintype I] [Fintype G] (f : G → I → ℝ) :
    avg (fun G => ∑ i, f G i) = ∑ i, avg (fun G => f G i) := by
  rw [avg,Finset.sum_comm,Finset.sum_div]
  rfl

theorem joint_lower (f : (X → Y) → ℝ) (keys : Fin m → X)
    (c : (X → Y) → Fin m → ℝ) (δ : ℝ) (R : ℕ)
    (nf : ∀ H, 0 ≤ f H) (valid : ∀ H i, 0 ≤ c H i ∧ c H i ≤ 1)
    (cover : ∀ H i, fiber f (keys i) H ≤ c H i + δ) (pos : 0 < δ) :
    (R:ℝ) * avg f ≤ R * avg (fun H => f H*within R (c H)) +
      (1+R*δ) * exposure f keys := by
  have point (H : X → Y) := weighted (c H)
    (fun i => (valid H i).1) (fun i => (valid H i).2) R (f H) δ (nf H) pos
  have h := avg_mono point
  rw [avg_add,ShellTicket.avg_scale,ShellTicket.avg_scale,
    ShellTicket.avg_scale,exchange_sum] at h
  have term (i : Fin m) := local_ratio f nf (keys i) (fun G => c G i + δ) (fun G => cover G i)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => term i
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left total (by positivity)))

end Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared
