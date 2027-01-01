import CryptixProofs.CertiAkita.DirectExtractRepeatLaw

/-!
# Sequential waiting under a shared attempt cap

A miss consumes one attempt and keeps the current lane. Taking the
specified reply consumes one attempt and advances exactly one lane.
Once all lanes have been completed, unused attempts carry no weight.
Neither the recurrence nor its expansion assumes a relation between
the two real-valued factors.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Shallow.ShellAdvantage.Shared (Delays count)

private def runWait : (R m : ℕ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ
  | _, 0, _, _ => 1
  | 0, _+1, _, _ => 0
  | R+1, m+1, miss, take =>
      miss 0 * runWait R (m+1) miss take +
      take 0 * runWait R m (fun i => miss i.succ) (fun i => take i.succ)

def wait {m : ℕ} (miss take : Fin m → ℝ) (R : ℕ) := runWait R m miss take

theorem wait_zero (miss take : Fin 0 → ℝ) (R : ℕ) : wait miss take R = 1 := by
  cases R <;> rfl

theorem wait_empty {m : ℕ} (miss take : Fin (m+1) → ℝ) : wait miss take 0 = 0 := rfl

theorem wait_step {m : ℕ} (miss take : Fin (m+1) → ℝ) (R : ℕ) :
    wait miss take (R+1) = miss 0 * wait miss take R +
      take 0 * wait (fun i : Fin m => miss i.succ) (fun i : Fin m => take i.succ) R := rfl

namespace Expansion

variable {m cap : ℕ}

/-- The delay alphabet has size cap even when fewer attempts remain. -/
def term (miss take : Fin m → ℝ) (R : ℕ) (t : Delays m cap) :=
  if count t ≤ R then ∏ i, ((miss i)^(t i).val * take i) else 0

def box (miss take : Fin m → ℝ) (cap R : ℕ) :=
  ∑ t : Delays m cap, term miss take R t

def prepend (j : Fin cap) (t : Delays m cap) : Delays (m+1) cap :=
  Fin.cons (α:=fun _ => Fin cap) j t

def group (miss take : Fin (m+1) → ℝ) (R : ℕ) (j : Fin cap) :=
  ∑ t : Delays m cap, term miss take R (prepend j t)

theorem split_first (miss take : Fin (m+1) → ℝ) (cap R : ℕ) :
    box miss take cap R = ∑ j : Fin cap, group miss take R j := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin cap)
  rw [box,← Equiv.sum_comp e,Fintype.sum_prod_type]
  rfl

theorem term_cons (miss take : Fin (m+1) → ℝ) (R : ℕ)
    (j : Fin cap) (t : Delays m cap) :
    term miss take R (prepend j t) =
      if j.val+1 + count t ≤ R then
        (miss 0 ^ j.val * take 0) *
          ∏ i : Fin m, (miss i.succ ^ (t i).val * take i.succ)
      else 0 := by
  rw [term,count,Fin.sum_univ_succ,Fin.prod_univ_succ]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,count]
  rfl

theorem first_take (miss take : Fin (m+1) → ℝ) (cap R : ℕ) :
    group miss take (R+1) (0 : Fin (cap+1)) =
      take 0 * box (fun i : Fin m => miss i.succ) (fun i : Fin m => take i.succ)
        (cap+1) R := by
  rw [group,box,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have fit : 0+1 + count t ≤ R+1 ↔ count t ≤ R := by omega
  rw [term_cons]
  simp only [Fin.val_zero,fit,pow_zero,one_mul,term,mul_ite,mul_zero]

theorem first_miss (miss take : Fin (m+1) → ℝ) (R : ℕ) (j : Fin cap) :
    group miss take (R+1) j.succ = miss 0 * group miss take R j.castSucc := by
  rw [group,group,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have fit : j.val+1+1 + count t ≤ R+1 ↔ j.val+1 + count t ≤ R := by omega
  rw [term_cons,term_cons]
  simp only [Fin.val_succ,Fin.val_castSucc,fit,pow_succ',mul_assoc,mul_ite,mul_zero]

theorem last_absent (miss take : Fin (m+1) → ℝ) {R : ℕ} (room : R ≤ cap) :
    group miss take R (Fin.last cap) = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [term_cons,Fin.val_last,ite_eq_right (by omega)]

theorem step (miss take : Fin (m+1) → ℝ) {R : ℕ} (room : R ≤ cap) :
    box miss take (cap+1) (R+1) =
      miss 0 * box miss take (cap+1) R +
        take 0 * box (fun i : Fin m => miss i.succ) (fun i : Fin m => take i.succ)
          (cap+1) R := by
  have tail : box miss take (cap+1) R =
      ∑ j : Fin cap, group miss take R j.castSucc := by
    rw [split_first,Fin.sum_univ_castSucc,last_absent miss take room,add_zero]
  rw [split_first,Fin.sum_univ_succ,first_take,tail,Finset.mul_sum,add_comm]
  simp only [first_miss]

end Expansion

end Cryptix.CertiAkita.Direct.Control
