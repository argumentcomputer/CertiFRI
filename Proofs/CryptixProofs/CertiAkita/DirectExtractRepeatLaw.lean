import CryptixProofs.CertiAkita.ShellAdvantageAccepted

/-!
# A total attempt budget for fresh-neighbor extraction

Each coordinate uses a geometric waiting time. A successful draw at
index j consumes j+1 attempts, counting the j earlier failures. Allow
the run to continue exactly when the cumulative count fits the public
budget R. The finite calculation includes the cost of an exhausted
coordinate. It does not assume independence after averaging the oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared

open ShellJoint
open ShellTicket (rate)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical


variable {m R : ℕ}

def waitMass (x : ℝ) (j : ℕ) := (1-x)^j*x

def spent (R : ℕ) (x : ℝ) :=
  R*(1-x)^R + ∑ j : Fin R, (j.val+1:ℝ)*waitMass x j.val

theorem one_law (R : ℕ) (x : ℝ) :
    (∑ j : Fin R, waitMass x j.val) = 1-(1-x)^R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    rw [waitMass]
    ring

theorem spent_succ (R : ℕ) (x : ℝ) : spent (R+1) x = spent R x + (1-x)^R := by
  unfold spent
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,waitMass,pow_succ,Nat.cast_succ]
  ring

theorem spent_geometric (R : ℕ) (x : ℝ) :
    x * spent R x = 1-(1-x)^R := by
  induction R with
  | zero => simp [spent]
  | succ R ih =>
    rw [spent_succ,mul_add,ih,pow_succ]
    ring

theorem spent_bound (R : ℕ) {x : ℝ} (nx : 0 ≤ x) (sx : x ≤ 1) :
    spent R x ≤ R := by
  induction R with
  | zero => simp [spent]
  | succ R ih =>
    rw [spent_succ,Nat.cast_succ]
    exact add_le_add ih (pow_le_one₀ (sub_nonneg.mpr sx) (sub_le_self _ nx))

theorem ratio_cost (R : ℕ) {x δ : ℝ} (nx : 0 ≤ x) (sx : x ≤ 1) (pos : 0 < δ) :
    spent R x ≤ (1+R*δ)/(x+δ) := by
  rw [le_div_iff₀ (by positivity : 0 < x+δ),mul_add,mul_comm _ x,spent_geometric]
  exact add_le_add (sub_le_self _ (pow_nonneg (sub_nonneg.mpr sx) _))
    (mul_le_mul_of_nonneg_right (spent_bound R nx sx) pos.le)

abbrev Delays (m R : ℕ) := Fin m → Fin R

def count (w : Delays m R) := ∑ i, ((w i).val+1)

def timeMass (x : Fin m → ℝ) (w : Delays m R) :=
  ∏ i, waitMass (x i) (w i).val

def within (R : ℕ) (x : Fin m → ℝ) :=
  ∑ w : Delays m R, if count w ≤ R then timeMass x w else 0

variable (x : Fin m → ℝ) (nx : ∀ i, 0 ≤ x i) (sx : ∀ i, x i ≤ 1)

theorem unrestricted (R : ℕ) :
    (∑ w : Delays m R, timeMass x w) = ∏ i, (1-(1-x i)^R) := by
  simp_rw [← one_law]
  exact (Fintype.prod_sum (κ := fun _ : Fin m => Fin R)
    (fun i j => waitMass (x i) j.val)).symm

include nx sx

theorem delay_nonneg (w : Delays m R) : 0 ≤ timeMass x w :=
  Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (sx i)) _) (nx i)

theorem missing (R : ℕ) (s : Finset (Fin m)) :
    1 ≤ (∏ i ∈ s, (1-(1-x i)^R)) + ∑ i ∈ s, (1-x i)^R := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h]
    have small : (∏ j ∈ s, (1-(1-x j)^R)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ =>
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (sx j)) (sub_le_self _ (nx j))))
        (fun j _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (sx j)) _))
    have extra := mul_le_mul_of_nonneg_left small (pow_nonneg (sub_nonneg.mpr (sx i)) R)
    linarith only [extra,ih]

theorem duration (R : ℕ) (j : Fin m) :
    (∑ w : Delays m R, ((w j).val+1:ℝ) * timeMass x w) ≤
    ∑ n : Fin R, (n.val+1:ℝ) * waitMass (x j) n.val := by
  let f := fun (i : Fin m) (n : Fin R) =>
    if i = j then (n.val+1:ℝ)*waitMass (x j) n.val else waitMass (x i) n.val
  have atIndex (w : Delays m R) :
      ((w j).val+1:ℝ) * timeMass x w = ∏ i, f i (w i) := by
    rw [timeMass,←Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ←Finset.mul_prod_erase Finset.univ (fun i => f i (w i)) (Finset.mem_univ j),←mul_assoc]
    congr 1
    · simp only [f,ite_true]
    · exact Finset.prod_congr rfl (fun i h => (ite_eq_right (Finset.mem_erase.mp h).1).symm)
  simp_rw [atIndex]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin R) f,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have lead : (∑ n, f j n) = ∑ n : Fin R, (n.val+1:ℝ)*waitMass (x j) n.val := by
    simp [f]
  rw [lead]
  refine mul_le_of_le_one_right (Finset.sum_nonneg (fun n _ => mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr (sx j)) _) (nx j)))) ?_
  refine Finset.prod_le_one₀ ?_ ?_
  · intro i hi
    simp only [f,ite_eq_right (Finset.mem_erase.mp hi).1,one_law]
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (sx i)) (sub_le_self _ (nx i)))
  · intro i hi
    simp only [f,ite_eq_right (Finset.mem_erase.mp hi).1,one_law]
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr (sx i)) _)

theorem total_duration (R : ℕ) :
    (R:ℝ) ≤ R*within R x + ∑ i, spent R (x i) := by
  have point (w : Delays m R) :
      (R:ℝ) * timeMass x w ≤ R*(if count w ≤ R then timeMass x w else 0) +
        ∑ i, ((w i).val+1:ℝ) * timeMass x w := by
    rw [← Finset.sum_mul]
    have ticks : (∑ i, ((w i).val+1:ℝ)) = (count w:ℝ) := by
      unfold count
      push_cast
      rfl
    rw [ticks]
    have pos := delay_nonneg x nx sx w
    split
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pos)
    · next past =>
      rw [mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge past)) pos
  have avg := Finset.sum_le_sum (s := Finset.univ) fun w _ => point w
  rw [←Finset.mul_sum,unrestricted,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (w : Delays m R) (i : Fin m) =>
      ((w i).val+1:ℝ) * timeMass x w)] at avg
  have payment := Finset.sum_le_sum (s := Finset.univ) fun i _ => duration x nx sx R i
  have starts := mul_le_mul_of_nonneg_left (missing x nx sx R Finset.univ) (Nat.cast_nonneg R)
  rw [mul_one,mul_add] at starts
  unfold spent within
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [avg,payment,starts]

theorem weighted (R : ℕ) (a δ : ℝ) (na : 0 ≤ a) (pos : 0 < δ) :
    (R:ℝ)*a ≤ R*(a*within R x) + (1+R*δ)*∑ i, a/(x i+δ) := by
  have w := mul_le_mul_of_nonneg_left (total_duration x nx sx R) na
  have charge := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (ratio_cost R (nx i) (sx i) pos) na
  rw [←Finset.mul_sum] at charge
  have swap (i : Fin m) : a*((1+R*δ)/(x i+δ)) = (1+R*δ)*(a/(x i+δ)) := by ring
  simp_rw [swap] at charge
  rw [←Finset.mul_sum] at charge
  linarith only [w,charge]

end Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared
