import CryptixProofs.CertiAkita.DirectExtractRepeatLaw

/-!
# The actual selected row with a shared stopping rule

The original accepted measurement chooses the site. At each coordinate
the prover is prepared afresh with a single substituted digest.
A successful transcript records the failures before each retained
reply and consumes at most R total such preparations. The individual
failure outputs have been summed out.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared

open ShellJoint
open ShellTicket (rate)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical


variable {p : Plan} {B W : Type} [Fintype W]
  (F : Family p B W) (v : Site p) (H : ShellTicket.Table p)
  {R : ℕ} (d : Delays (F.rows v).m R) (w : Packet p W) (z : Neighbors F v)

/-- The anchor occurs once, and the cap is shared over all coordinates. -/
def timed :=
  if count d ≤ R then
    (∏ i, (1-chance F v H i)^(d i).val) * mass F v H 1 w z
  else 0

theorem timed_eq (fit : count d ≤ R) :
    timed F v H d w z = anchor F v H w *
      ∏ i, ((1-chance F v H i)^(d i).val * kept F v H i (z i)) := by
  simp only [timed,ite_eq_left fit,mass,first,mul_zero,add_zero,Finset.prod_mul_distrib]
  ring

theorem timed_nonneg : 0 ≤ timed F v H d w z := by
  unfold timed
  split
  · exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      pow_nonneg (sub_nonneg.mpr (chance_bounds F v H i).2) _) (mass_nonneg ..)
  · exact le_rfl

theorem timed_support (nz : timed F v H d w z ≠ 0) :
    count d ≤ R ∧ mass F v H 1 w z ≠ 0 := by
  unfold timed at nz
  split at nz
  · next h => exact ⟨h,right_ne_zero_of_mul nz⟩
  · exact False.elim (nz rfl)

theorem checked_log (nz : timed F v H d w z ≠ 0) :
    let s := F.rows v
    Checked s.A s.images (F.indexed.base H v) (F.limits v) (entry ∘ log F v H w z) :=
  checked F v H (timed_support F v H d w z nz).2

/-- The sums over retained fresh replies are products only at the fixed
table H and the parent v chosen by the accepted anchor. -/
theorem timed_law :
    (∑ w, ∑ z, timed F v H d w z) = F.indexed.acceptAt v H *
      (if count d ≤ R then timeMass (chance F v H) d else 0) := by
  by_cases h : count d ≤ R
  · simp_rw [timed_eq F v H d _ _ h]
    rw [ite_eq_left h]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,anchor_sum]
    unfold timeMass waitMass
    have eq (i : Fin (F.rows v).m) :
        (1-chance F v H i)^(d i).val * chance F v H i =
          ∑ a, (1-chance F v H i)^(d i).val * kept F v H i a :=
      Finset.mul_sum ..
    simp_rw [eq]
    exact congrArg (F.indexed.acceptAt v H * ·)
      (Fintype.prod_sum (κ := fun _ : Fin (F.rows v).m => Draw p W)
        (fun i a => (1-chance F v H i)^(d i).val * kept F v H i a)).symm
  · simp only [timed,ite_eq_right h,Finset.sum_const_zero,mul_zero]

def successAt (R : ℕ) :=
  ∑ d : Delays (F.rows v).m R, ∑ w, ∑ z, timed F v H d w z

theorem success_law (R : ℕ) :
    successAt F v H R = F.indexed.acceptAt v H * within R (chance F v H) := by
  unfold successAt within
  simp_rw [timed_law]
  rw [Finset.mul_sum]

theorem upper (R : ℕ) :
    successAt F v H R ≤ F.indexed.acceptAt v H := by
  let x := chance F v H
  have nx (i) := (chance_bounds F v H i).1
  have sx (i) := (chance_bounds F v H i).2
  have reduce : within R x ≤ ∑ d : Delays (F.rows v).m R, timeMass x d := by
    refine Finset.sum_le_sum (fun d _ => ?_)
    split
    · exact le_rfl
    · exact delay_nonneg x nx sx d
  rw [success_law]
  refine mul_le_of_le_one_right (F.indexed.accept_bounds v H).1 ?_
  refine reduce.trans ?_
  rw [unrestricted]
  exact Finset.prod_le_one₀ (fun i _ =>
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (sx i)) (sub_le_self _ (nx i))))
    (fun i _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (sx i)) _))

def siteMass (R : ℕ) := avg fun G => successAt F v G R

private theorem exchange {I G : Type} [Fintype I] [Fintype G] (f : G → I → ℝ) :
    avg (fun G => ∑ i, f G i) = ∑ i, avg (fun G => f G i) := by
  rw [avg, Finset.sum_comm, Finset.sum_div]
  rfl

attribute [local irreducible] ShellTicket.rate chance Machine.acceptAt

theorem site_lower (R : ℕ) :
    (R:ℝ) * F.indexed.acceptance v ≤ R * siteMass F v R +
      (1+R*rate) * (F.rows v).m := by
  have point (G : ShellTicket.Table p) := weighted (chance F v G)
    (fun i => (chance_bounds F v G i).1) (fun i => (chance_bounds F v G i).2)
    R (F.indexed.acceptAt v G) rate (F.indexed.accept_bounds v G).1 rate_pos
  have base := avg_mono point
  simp_rw [←success_law] at base
  rw [avg_add,ShellTicket.avg_scale,ShellTicket.avg_scale,
    ShellTicket.avg_scale,exchange,← Machine.accept_law] at base
  have term (i : Fin (F.rows v).m) :=
    avg_ratio (F.indexed.acceptAt v) (fun G => (F.indexed.accept_bounds v G).1)
      (lane F v i) (fun G => chance F v G i + rate) (fun G => discard F v G i)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => term i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at total
  have h := rate_pos
  exact base.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left total (by positivity)))

end Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared
