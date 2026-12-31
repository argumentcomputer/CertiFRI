import CryptixProofs.CertiAkita.ShellJointEvent

/-!
# Many coordinates on one common oracle

A small success probability averaged over replacements of one digest
costs at most that threshold in original acceptance. The condition
itself is unchanged by replacing that digest. We use this observation
once per live coordinate and charge the independent conflict check
where needed. Only after finding an oracle with all the required
conditional probabilities do we multiply trial probabilities.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Cryptix.CertiFRI.Oracle.Program
open ShellTicket (factor rate)
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

private def swap (x : X) (z : (X → Y) × Y) :=
  (Function.update z.1 x z.2,z.1 x)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private theorem involution (x : X) : Function.Involutive (swap (Y := Y) x) := by
  rintro ⟨H,d⟩
  simp [swap]

private theorem preserve (f : (X → Y) → ℝ) (x : X) : avg f = avg (fiber f x) := by
  let e := Function.Involutive.toPerm (swap (Y := Y) x) (involution x)
  let g := fun z : (X → Y) × Y => f z.1
  calc
    _ = avg g := by rw [avg_prod];simp only [g,avg_const]
    _ = avg (fun z => g (e z)) := by unfold avg;rw [Equiv.sum_comp e g]
    _ = _ := by rw [avg_prod];rfl

def lost (f : (X → Y) → ℝ) (x : X) (t : ℝ) (H : X → Y) :=
  if fiber f x H ≤ t then f H else 0

theorem lost_bound (f : (X → Y) → ℝ) (x : X) {t : ℝ} (pos : 0 ≤ t) :
    avg (lost f x t) ≤ t := by
  rw [preserve _ x]
  refine (avg_mono fun H => ?_).trans (avg_const t).le
  have same (d : Y) : fiber f x (Function.update H x d) = fiber f x H := by
    simp only [fiber,Function.update_idem]
  change avg (fun d => if fiber f x (Function.update H x d) ≤ t then
      f (Function.update H x d) else 0) ≤ t
  by_cases small : fiber f x H ≤ t
  · simp only [same,ite_eq_left small]
    exact small
  · simp only [same,ite_eq_right small,avg_zero]
    exact pos

private theorem exchange {I G : Type} [Fintype I] [Fintype G] (f : G → I → ℝ) :
    avg (fun H => ∑ i, f H i) = ∑ i, avg (fun H => f H i) := by
  rw [avg,Finset.sum_comm,Finset.sum_div]
  rfl

namespace Machine

variable {p : Plan} {B W : Type} [Fintype W]
  (M : Machine p B W) (v : Site p) (η g : ℝ)

/-- The charged quantity is the actual checked conflict probability
per address, averaged over the same original oracle and summed over
the prescribed coordinates. -/
def evidence := ∑ i, avg fun H => M.collision H v i

def overlap (H : ShellTicket.Table p) : ℝ :=
  if ∀ i, g^3 ≤ M.marginal H v i then 1 else 0

def overlapRate := avg (M.overlap v g)

def charge (H : ShellTicket.Table p) (i : Fin (M.rows v).m) :=
  lost (M.acceptAt v) (M.target v i) (factor M.Q * (rate + g + η)) H +
    M.collision H v i / η^2

variable {η g} (cost : M.Budget) (pos : 0 < η) (ng : 0 ≤ g)
include cost pos ng

theorem account (H : ShellTicket.Table p) :
    M.acceptAt v H ≤ M.overlap v g H + ∑ i, M.charge v η g H i := by
  have nn (i : Fin (M.rows v).m) : 0 ≤ M.charge v η g H i := by
    refine add_nonneg ?_ (div_nonneg (M.collision_nonneg H v i) (sq_nonneg _))
    unfold lost
    split
    · exact (M.accept_bounds v H).1
    · exact le_rfl
  rw [overlap]
  split
  · exact (M.accept_bounds v H).2.trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i))
  · next absent =>
    push Not at absent
    obtain ⟨i,bad⟩ := absent
    rw [zero_add]
    refine le_trans ?_ (Finset.single_le_sum (f := M.charge v η g H)
      (fun j _ => nn j) (Finset.mem_univ i))
    rw [charge]
    by_cases cheap : M.collision H v i ≤ η^2
    · rw [lost,ite_eq_left (M.low v cost H i pos.le ng cheap bad.le)]
      exact le_add_of_nonneg_right (div_nonneg (M.collision_nonneg H v i) (sq_nonneg _))
    · have exceeds : 1 ≤ M.collision H v i / η^2 :=
        (one_le_div (by positivity : 0 < η^2)).mpr (le_of_not_ge cheap)
      refine (M.accept_bounds v H).2.trans (exceeds.trans (le_add_of_nonneg_left ?_))
      unfold lost
      split
      · exact (M.accept_bounds v H).1
      · exact le_rfl

theorem coverage :
    M.acceptance v ≤ M.overlapRate v g +
      ((M.rows v).m * (factor M.Q * (rate + g + η)) + M.evidence v / η^2) := by
  have nn : 0 ≤ factor M.Q * (rate + g + η) := by unfold factor rate; positivity
  rw [accept_law]
  have first := avg_mono (M.account v cost pos ng)
  rw [avg_add,exchange (M.charge v η g)] at first
  refine first.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ i, (factor M.Q * (rate + g + η) +
          avg (fun H => M.collision H v i) / η^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [charge,avg_add]
      refine add_le_add (lost_bound _ _ nn) ?_
      rw [avg,avg,← Finset.sum_div,div_right_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,←Finset.sum_div,evidence]

omit cost pos in
theorem multiply :
    (g^3)^(M.rows v).m * M.overlapRate v g ≤ M.probability v := by
  rw [law,overlapRate,←ShellTicket.avg_scale]
  refine avg_mono fun H => ?_
  rw [overlap]
  split
  · next all =>
    rw [mul_one]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin (M.rows v).m => g^3) (g := M.marginal H v)
      (fun _ _ => pow_nonneg ng 3) (fun i _ => all i)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  · rw [mul_zero]
    exact Finset.prod_nonneg fun i _ => M.marginal_nonneg H v i

/-- Joint lower bound for fresh independent preparations at a fixed
site on a common oracle. The loss and the exponential dependence on
the live coordinate count are explicit. -/
theorem joint_lower :
    (g^3)^(M.rows v).m * (M.acceptance v -
      ((M.rows v).m * (factor M.Q * (rate + g + η)) + M.evidence v / η^2)) ≤
      M.probability v :=
  (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (M.coverage v cost pos ng))
    (pow_nonneg (pow_nonneg ng 3) _)).trans (M.multiply v ng)

end Machine
end Cryptix.CertiAkita.Shallow.ShellJoint
