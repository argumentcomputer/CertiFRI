import CryptixProofs.CertiAkita.ShellJointCover

/-!
# Bounded repetition at a fixed site and oracle

Each attempt uses a fresh preparation. Record the first success at
each index, with at most R attempts there. An unsuccessful attempt
keeps precisely the complement of the mass of the desired outcomes.
Each repetition starts anew without conditioning a quantum state.
For a lower bound g³ per coordinate, Rg³ ≥ 2m suffices to keep at
least half of the common-oracle overlap probability.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint.Machine

open Cryptix.CertiFRI.Oracle.Program
open ShellTicket (factor rate)
open scoped Classical

private theorem bernoulli {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 1) {R m : ℕ}
    (enough : 2*m ≤ (R:ℝ)*x) : 1/2 ≤ (1-(1-x)^R)^m := by
  have a := one_add_mul_le_pow (show -2 ≤ x by linarith) R
  have pow : 0 ≤ (1-x)^R := pow_nonneg (sub_nonneg.mpr small) _
  have low : (1-x)^R ≤ 1 := pow_le_one₀ (sub_nonneg.mpr small)
    (sub_le_self _ nonneg)
  have b : (2*m : ℝ)*(1-x)^R ≤ 1 := by
    have h : (2*m:ℝ) ≤ (1+x)^R := by linarith only [a,enough]
    refine (mul_le_mul_of_nonneg_right h pow).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr small))
      (by nlinarith [sq_nonneg x])
  have c := one_add_mul_le_pow (show -2 ≤ -((1-x)^R) by linarith) m
  rw [← sub_eq_add_neg] at c
  linarith only [b,c]

variable {p : Plan} {B W : Type} [Fintype W]
  (M : Machine p B W) (H : ShellTicket.Table p) (v : Site p)
  (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q)

def first : ℕ → ℝ
  | 0 => 0
  | R+1 => M.mass H v i z + (1-M.marginal H v i) * first R

def repeated (R : ℕ) (a : M.Log v) :=
  ∏ k, M.first H v k (a k) R

def total (R : ℕ) := avg fun G => ∑ a : M.Log v, M.repeated G v R a

theorem first_sum (R : ℕ) :
    (∑ a, M.first H v i a R) = 1 - (1-M.marginal H v i)^R := by
  induction R with
  | zero => simp only [first,Finset.sum_const_zero,pow_zero,sub_self]
  | succ R ih =>
    simp only [first,Finset.sum_add_distrib,←Finset.mul_sum,ih,pow_succ]
    change M.marginal H v i + _ = _
    ring

theorem first_support {R : ℕ} (nz : M.first H v i z R ≠ 0) :
    M.mass H v i z ≠ 0 := by
  intro zero
  apply nz
  clear nz
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [first,zero,ih,mul_zero,add_zero]

theorem repeat_support (R : ℕ) (a : M.Log v) (nz : M.repeated H v R a ≠ 0) :
    M.joint H v a ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    M.first_support H v j (a j) (R := R) (fun no => nz (Finset.prod_eq_zero hj no))

theorem sum_repeated (R : ℕ) :
    (∑ a : M.Log v, M.repeated H v R a) =
      ∏ k, (1-(1-M.marginal H v k)^R) := by
  simp_rw [←first_sum]
  exact (Fintype.prod_sum (κ := fun _ : Fin (M.rows v).m => Record (M.rows v) M.Q)
    (fun k a => M.first H v k a R)).symm

theorem total_one : M.total v 1 = M.probability v := by
  simp only [total,repeated,first,mul_zero,add_zero,probability,joint]

variable (cost : M.Budget)
include cost

theorem first_nonneg (R : ℕ) : 0 ≤ M.first H v i z R := by
  induction R with
  | zero => exact le_rfl
  | succ R ih =>
    rw [first]
    exact add_nonneg (M.mass_nonneg H v i z)
      (mul_nonneg (sub_nonneg.mpr (M.marginal_le H v i cost)) ih)

theorem repeated_nonneg (R : ℕ) (a : M.Log v) : 0 ≤ M.repeated H v R a :=
  Finset.prod_nonneg fun j _ => M.first_nonneg H v j (a j) cost R

theorem total_bounds (R : ℕ) : 0 ≤ M.total v R ∧ M.total v R ≤ 1 := by
  constructor
  · exact avg_zero.symm.le.trans (avg_mono fun G => Finset.sum_nonneg
      fun a _ => M.repeated_nonneg G v cost R a)
  · refine (avg_mono fun G => ?_).trans (avg_const 1).le
    rw [sum_repeated]
    apply Finset.prod_le_one₀
    · exact fun j _ => sub_nonneg.mpr (pow_le_one₀
        (sub_nonneg.mpr (M.marginal_le G v j cost)) (sub_le_self _ (M.marginal_nonneg G v j)))
    · exact fun j _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (M.marginal_le G v j cost)) _)

variable {g η : ℝ} (ng : 0 ≤ g) (sg : g ≤ 1) (R : ℕ)
  (enough : 2*(M.rows v).m ≤ (R:ℝ)*g^3)
include ng sg enough

theorem amplify : (1/2) * M.overlapRate v g ≤ M.total v R := by
  rw [overlapRate,←ShellTicket.avg_scale]
  refine avg_mono fun G => ?_
  rw [overlap]
  split
  · next all =>
    rw [mul_one,sum_repeated]
    have nonneg := pow_nonneg ng 3
    have small := pow_le_one₀ ng sg (n := 3)
    refine (bernoulli nonneg small enough).trans ?_
    have comparison := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin (M.rows v).m => 1-(1-g^3)^R)
      (g := fun j => 1-(1-M.marginal G v j)^R)
      (fun _ _ => sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr small) (sub_le_self _ nonneg)))
      (fun i _ => sub_le_sub_left (pow_le_pow_left₀
        (sub_nonneg.mpr (M.marginal_le G v i cost)) (sub_le_sub_left (all i) 1) R) 1)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using comparison
  · rw [mul_zero]
    exact Finset.sum_nonneg fun a _ => M.repeated_nonneg G v cost R a

theorem amplified (pos : 0 < η) :
    M.acceptance v ≤
      (M.rows v).m * (factor M.Q * (rate + g + η)) + M.evidence v / η^2 + 2 * M.total v R := by
  linarith only [M.coverage v cost pos ng,M.amplify v cost ng sg R enough]

end Cryptix.CertiAkita.Shallow.ShellJoint.Machine
