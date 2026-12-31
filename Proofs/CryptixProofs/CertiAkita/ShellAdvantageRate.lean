import CryptixProofs.CertiAkita.ShellAdvantageLaw

/-!
# Coverage on the common oracle

Low one-coordinate averages each remove at most the stated threshold
in original accepting mass. On the remaining tables all conditional
neighbor probabilities are large. The resulting product is bounded
before averaging over the original table.

For chance at least 1/D, D independent attempts suffice to halve
failure at one coordinate. Repeating this block a logarithmic number
of times keeps the joint success factor at least one half.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (rate)
open Cryptix.CertiFRI.Oracle.Program

theorem rate_pos : 0 < rate := by unfold rate;positivity

attribute [local irreducible] ShellTicket.rate

def rounds (D k : ℕ) := D * (k.log2+2)

theorem rounds_le (D k : ℕ) : rounds D k ≤ D*(k+2) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) 2)

def retainedRate (k R : ℕ) (g : ℝ) : ℝ := (1-(1-g)^R)^k

theorem attenuated {k R : ℕ} {g : ℝ} (ng : 0 ≤ g) (sg : g ≤ 1) :
    0 ≤ retainedRate k R g :=
  pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr sg) (sub_le_self _ ng))) _

theorem half {D : ℕ} (hd : 0 < D) (k : ℕ) :
    1/2 ≤ retainedRate k (rounds D k) (cutoff D) := by
  let g := cutoff D
  have ng : 0 ≤ g := (cut_pos hd).le
  have sg : g ≤ 1 := cut_small hd
  have eq : (D:ℝ)*g = 1 := by
    unfold g cutoff
    field_simp
  have big : (2:ℝ) ≤ (1+g)^D := by
    have h := one_add_mul_le_pow (show -2 ≤ g by linarith) D
    rw [eq] at h
    exact le_trans (by norm_num) h
  have low : (1-g)^D ≤ 1/2 := by
    have bound := mul_le_mul_of_nonneg_left big (pow_nonneg (sub_nonneg.mpr sg) D)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine bound.trans ?_
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr sg) (by positivity)) (by nlinarith [sq_nonneg g])
  have scale : (2:ℝ)*k ≤ 2^(k.log2+2) := by
    have h : 2*k ≤ 2^(k.log2+2) := by
      rw [pow_succ]
      have : k < 2^(k.log2+1) := Nat.lt_log2_self
      omega
    exact_mod_cast h
  have small : (2:ℝ)*k*(1-g)^rounds D k ≤ 1 := by
    rw [rounds,pow_mul]
    have up := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr sg) D) low (k.log2+2)
    refine (mul_le_mul scale up (pow_nonneg (pow_nonneg (sub_nonneg.mpr sg) D) _) (by positivity)).trans ?_
    rw [←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow]
  have tail : (1-g)^rounds D k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr sg) (sub_le_self _ ng)
  have c := one_add_mul_le_pow (show -2 ≤ -((1-g)^rounds D k) by linarith) k
  rw [←sub_eq_add_neg] at c
  change 1/2 ≤ (1-(1-g)^rounds D k)^k
  linarith only [c,small]

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (v : Site p) (H : ShellTicket.Table p) {k : ℕ} (width : (F.rows v).m ≤ k)
  {g : ℝ} (ng : 0 ≤ g) (sg : g ≤ 1) (R : ℕ)

def missing (g : ℝ) :=
  ∑ i, lost (F.indexed.acceptAt v) (lane F v i) (rate + g) H

include ng in
theorem missing_bound :
    avg (fun G => missing F v G g) ≤ (F.rows v).m * (rate + g) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    lost_bound (F.indexed.acceptAt v) (lane F v i) (add_nonneg rate_pos.le ng)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold avg missing
  rw [Finset.sum_comm,Finset.sum_div]
  exact h

private theorem nn (i : Fin (F.rows v).m) :
    0 ≤ lost (F.indexed.acceptAt v) (lane F v i) (rate+g) H := by
  unfold lost
  split
  · exact (F.indexed.accept_bounds v H).1
  · exact le_rfl

private theorem factors {m : ℕ} (c : Fin m → ℝ) (upper : ∀ i, c i ≤ 1)
    (live : m ≤ k) (positive : 0 ≤ g) (small : g ≤ 1) (good : ∀ i, g ≤ c i) :
    retainedRate k R g ≤ ∏ i, (1-(1-c i)^R) := by
    have one : 0 ≤ 1-(1-g)^R :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr small) (sub_le_self _ positive))
    have le : 1-(1-g)^R ≤ 1 :=
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr small) _)
    have per := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin m => 1-(1-g)^R)
      (g := fun j => 1-(1-c j)^R)
      (fun _ _ => one)
      (fun i _ => sub_le_sub_left (pow_le_pow_left₀
        (sub_nonneg.mpr (upper i)) (sub_le_sub_left (good i) 1) R) 1)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at per
    exact (pow_le_pow_of_le_one one le live).trans per

include width ng sg

attribute [local irreducible] chance Machine.acceptAt fiber

theorem point :
    retainedRate k R g * (F.indexed.acceptAt v H - missing F v H g) ≤
      obtained F v H R := by
  by_cases good : ∀ i, g ≤ chance F v H i
  · rw [law,mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _
      (Finset.sum_nonneg fun i _ => nn F v H i)) (attenuated ng sg)) ?_
    exact mul_le_mul_of_nonneg_left (factors R _ (fun i => (chance_bounds F v H i).2) width ng sg good)
      (F.indexed.accept_bounds v H).1
  · push Not at good
    obtain ⟨i,bad⟩ := good
    have cheap : fiber (F.indexed.acceptAt v) (lane F v i) H ≤ rate+g :=
      (discard F v H i).trans ((add_le_add bad.le le_rfl).trans_eq (add_comm ..))
    have charge : F.indexed.acceptAt v H ≤ missing F v H g := by
      have paid := Finset.single_le_sum (f := fun j =>
        lost (F.indexed.acceptAt v) (lane F v j) (rate+g) H)
        (fun j _ => nn F v H j) (Finset.mem_univ i)
      rw [lost,ite_eq_left cheap] at paid
      exact paid
    exact (mul_nonpos_of_nonneg_of_nonpos (attenuated ng sg) (sub_nonpos.mpr charge)).trans
      (obtained_bounds ..).1

theorem recovery :
    retainedRate k R g * (F.indexed.acceptance v - k * (rate + g)) ≤
      probability F v R := by
  have h := avg_mono fun G => point F v G width ng sg R
  rw [ShellTicket.avg_scale] at h
  have sub {X : Type} [Fintype X] (f g : X → ℝ) :
      avg (fun i => f i - g i) = avg f - avg g := by
    rw [avg,avg,avg,←sub_div,Finset.sum_sub_distrib]
  rw [sub,←Machine.accept_law] at h
  have le := (missing_bound F v ng).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr width) (add_nonneg rate_pos.le ng))
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left le _) (attenuated ng sg)) h

theorem single :
    g^k * (F.indexed.acceptance v - k * (rate + g)) ≤ probability F v 1 := by
  simpa only [retainedRate,pow_one,sub_sub_cancel] using recovery F v width ng sg 1

end Cryptix.CertiAkita.Shallow.ShellAdvantage
