import CryptixProofs.CertiAkita.DirectExtractTreeDelay

/-!
# Marginalizing the later descendant cost

The first part of each outer attempt is just an original measurement
on the substituted table. The experiment never tries a second child
tree for the same position after an unusable stop. The probability
that this abort happened is bounded by averaging over the changed
entry again. The child deficit therefore pays once per retained
position, independently of the first waiting budget.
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


private theorem fiber_sub (a f : Hash → ℝ) (x : Space) (H : Hash) :
    fiber (fun G => a G - f G) x H = fiber a x H - fiber f x H := by
  simp only [fiber,avg,Finset.sum_sub_distrib,sub_div]

private theorem constant_on (f : Hash → ℝ) (x : Space) (H : Hash) (y : Digest64) :
    fiber f x (Function.update H x y) = fiber f x H := by
  simp [fiber,Function.update_idem]

theorem swap (a f : Hash → ℝ) (ok : Hash → ℝ) (x : Space) (S : ℕ)
    (nf : ∀ H, 0 ≤ f H) (small : ∀ H, f H ≤ a H) (upper : ∀ H, a H ≤ 1)
    (paid : ∀ H, fiber f x H ≤ ok H + loss) :
    (avg fun H => (a H * spent S (fiber a x H)) * (1/(S:ℝ) + (fiber a x H - ok H))) ≤
      (loss+1/(S:ℝ))*avg (occupation a x) + avg (fun G => a G-f G) := by
  let b := fun G => a G - f G
  let cost := fun H => 1/(S:ℝ)+loss+fiber b x H
  have na (H) : 0 ≤ a H := (nf H).trans (small H)
  have qsmall (H) : fiber a x H ≤ 1 :=
    (avg_mono fun d => upper (Function.update H x d)).trans (avg_const 1).le
  have nb (H) : 0 ≤ fiber b x H :=
    avg_zero.symm.le.trans (avg_mono fun d => sub_nonneg.mpr (small (Function.update H x d)))
  have bound (H) : 1/(S:ℝ) + (fiber a x H-ok H) ≤ cost H := by
    unfold cost b
    rw [fiber_sub]
    linarith only [paid H]
  have relax := avg_mono fun H =>
    mul_le_mul_of_nonneg_left (bound H) (mul_nonneg (na H) (spent_nn S (qsmall H)))
  refine relax.trans ?_
  let term := fun H => a H * spent S (fiber a x H) * cost H
  have reduce (H) : fiber term x H = fiber a x H * spent S (fiber a x H) * cost H := by
    have eq (d : Digest64) : cost (Function.update H x d) = cost H := by
      unfold cost
      rw [constant_on]
    unfold fiber term
    simp only [constant_on,eq,avg,←Finset.sum_mul]
    unfold fiber avg
    ring
  rw [←average_fiber term x]
  change avg _ ≤ _ + avg b
  rw [←average_fiber b x,←Shallow.ShellTicket.avg_scale,←avg_add]
  refine avg_mono fun H => ?_
  rw [reduce,occupation]
  split
  · next none =>
    rw [none,zero_mul,zero_mul,mul_zero,zero_add]
    exact nb H
  · have sc : fiber a x H * spent S (fiber a x H) ≤ 1 := by
      rw [spent_geometric]
      exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr (qsmall H)) _)
    have nz : 0 ≤ cost H := by
      unfold cost
      exact add_nonneg (add_nonneg (by positivity) loss_pos.le) (nb H)
    refine (mul_le_of_le_one_left nz sc).trans ?_
    rw [mul_one]
    unfold cost
    exact le_of_eq (by ring)

variable {W J K : Type} [Fintype W] [Fintype K] (C : Plan W J K)
  (R : ℕ) (D : Test C R) (j : J) (H : Hash)

def raw (C : Plan W J K) (j : J) := acceptAt C.prover C.queries (parent C j)

def hazard (C : Plan W J K) (j : J) (H : Hash) (i : Fin (C.first j).width) :=
  fiber (raw C j) ((C.first j).addr i) H

def deficit := raw C j H - initial C R D j H

theorem initial_le : initial C R D j H ≤ raw C j H := by
  refine le_trans ?_ (children_le C j R H)
  rw [←initial_partition C R D j H]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => ?_)
  unfold reject
  split
  · exact le_rfl
  · exact child_nn ..

theorem le_hazard (i : Fin (C.first j).width) :
    neighbor C R D j H i ≤ hazard C j H i := by
  unfold hazard fiber neighbor
  refine avg_mono fun d => ?_
  split
  · exact (bounds ..).1
  · exact initial_le ..

def efficientAt (S : ℕ) :=
  initial C R D j H * limited (hazard C j H) (neighbor C R D j H) S

theorem lean_parent (S : ℕ) (sp : 0 < S) :
    avg (raw C j) ≤ (avg fun G => efficientAt C R D j G S) +
      ((C.first j).width+1:ℝ) * avg (deficit C R D j) +
      (loss+1/(S:ℝ))*exposure (raw C j) (C.first j).addr := by
  have event (G : Hash) := weighted_delay (hazard C j G) (neighbor C R D j G)
    (fun i => (neighbor_bounds C R D j G i).1) (le_hazard C R D j G)
    (fun i => (avg_mono fun d => (bounds C.prover C.queries (parent C j)
      (Function.update G ((C.first j).addr i) d)).2).trans (avg_const 1).le)
    S (raw C j G) (initial C R D j G) (initial_bounds ..).1 (initial_le ..) sp
  have h := avg_mono event
  rw [avg_add,avg_add,exchange_sum] at h
  have each := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    swap (raw C j) (initial C R D j) (fun G => neighbor C R D j G i)
      ((C.first j).addr i) S (fun G => (initial_bounds ..).1)
      (fun G => initial_le ..) (fun G => (bounds ..).2)
      (fun G => discard C R D j G i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at each
  unfold efficientAt exposure deficit
  unfold hazard at h ⊢
  linarith only [h,each]

end Cryptix.CertiAkita.Direct.Extract.Tree
