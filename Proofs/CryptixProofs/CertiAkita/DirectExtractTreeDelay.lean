import CryptixProofs.CertiAkita.DirectExtractTreeSupport

/-!
# Abort instead of repeating an expensive child

A first-edge attempt stops waiting with probability q. Only mass
v ≤ q is usable. An unusable stop aborts the entire run. Waiting
failures cost one preparation each and never require a child run.
The exposure loss charges q-v times the truncated waiting mean.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract.Tree

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover probability)
open scoped Classical


variable {m R : ℕ}

theorem spent_sum (R : ℕ) (x : ℝ) :
    (∑ j : Fin R, (1-x)^j.val) = spent R x := by
  induction R with
  | zero => simp [spent]
  | succ R ih =>
    rw [Fin.sum_univ_castSucc,spent_succ]
    simp only [Fin.val_castSucc,Fin.val_last,ih]

theorem spent_nn (R : ℕ) {x : ℝ} (sx : x ≤ 1) : 0 ≤ spent R x := by
  rw [←spent_sum]
  exact Finset.sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr sx) _

theorem prod_loss (f g : Fin m → ℝ)
    (nf : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ g i) (sg : ∀ i, g i ≤ 1)
    (s : Finset (Fin m)) :
    (∏ i ∈ s, g i) - (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (g i - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have small := Finset.prod_le_one₀ (s := s)
      (fun j _ => (nf j).trans (le j)) (fun j _ => sg j)
    have term := mul_le_of_le_one_right (sub_nonneg.mpr (le i)) small
    have remain := mul_le_of_le_one_left
      (sub_nonneg.mpr (Finset.prod_le_prod₀ (s := s) (fun j _ => nf j) (fun j _ => le j)))
      ((le i).trans (sg i))
    linarith only [term,remain,ih]

variable (q v : Fin m → ℝ)

def usable (d : Delays m R) := ∏ i, (1-q i)^(d i).val * v i

def limited (R : ℕ) :=
  ∑ d : Delays m R, if count d ≤ R then usable q v d else 0

theorem unlimited (R : ℕ) :
    (∑ d : Delays m R, usable q v d) = ∏ i, v i * spent R (q i) := by
  unfold usable
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin R)
    (fun i j => (1-q i)^j.val * v i)]
  exact Finset.prod_congr rfl fun i _ => by rw [← Finset.sum_mul,spent_sum,mul_comm]

variable (nv : ∀ i, 0 ≤ v i) (le : ∀ i, v i ≤ q i) (sq : ∀ i, q i ≤ 1)
include nv le sq

theorem lost_mass (R : ℕ) :
    within R q - limited q v R ≤ ∑ i, (q i-v i)*spent R (q i) := by
  have point (d : Delays m R) : usable q v d ≤ timeMass q d :=
    Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr (sq i)) _) (nv i))
      (fun i _ => mul_le_mul_of_nonneg_left (le i) (pow_nonneg (sub_nonneg.mpr (sq i)) _))
  have relax : within R q - limited q v R ≤
      (∑ d : Delays m R, timeMass q d) - ∑ d : Delays m R, usable q v d := by
    rw [within,limited,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    split
    · exact le_rfl
    · rw [sub_self]
      exact sub_nonneg.mpr (point d)
  have all : (∑ d : Delays m R, timeMass q d) = ∏ i, q i * spent R (q i) := by
    rw [unrestricted]
    simp only [spent_geometric]
  rw [all,unlimited] at relax
  refine relax.trans ?_
  simp only [sub_mul]
  refine prod_loss _ _ (fun i => mul_nonneg (nv i) (spent_nn _ (sq i)))
    (fun i => mul_le_mul_of_nonneg_right (le i) (spent_nn _ (sq i))) ?_ _
  intro i
  rw [spent_geometric]
  exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr (sq i)) _)

theorem weighted_delay (R : ℕ) (a f : ℝ) (nf : 0 ≤ f) (small : f ≤ a)
    (positive : 0 < R) :
    a ≤ f * limited q v R + (a-f) +
      ∑ i, (a * spent R (q i)) * (1/(R:ℝ) + (q i-v i)) := by
  have nq (i) := (nv i).trans (le i)
  have loss := lost_mass q v nv le sq R
  have extra : 0 ≤ ∑ i, (q i-v i)*spent R (q i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (le i)) (spent_nn _ (sq i))
  have bound : 1 - within R q ≤ (∑ i, spent R (q i)) * (1/(R:ℝ)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [total_duration q nq sq R]
  have sum : (∑ i, (a * spent R (q i)) * (1/(R:ℝ) + (q i-v i))) =
      a * ((∑ i, spent R (q i)) * (1/(R:ℝ)) + ∑ i, (q i-v i)*spent R (q i)) := by
    rw [Finset.sum_mul,←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [sum]
  have cheap := mul_le_mul_of_nonneg_right small
    (add_nonneg (mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => spent_nn R (sq i))
      (by positivity : 0 ≤ 1/(R:ℝ))) extra)
  have total := mul_le_mul_of_nonneg_left (add_le_add bound loss) nf
  linarith only [cheap,total]

end Cryptix.CertiAkita.Direct.Extract.Tree
