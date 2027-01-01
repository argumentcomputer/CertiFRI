import CryptixProofs.CertiAkita.DirectExtractTreeChild

/-!
# Fresh first-edge preparations with checked descendants

An inner acceptance filter can examine the entire measured child
transcript. Its failed mass is charged before applying the first-edge
bound. Both the anchor and each qualifying outer reply must pass
this filter. It need not be independent of the changed table.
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


variable {W J K : Type} [Fintype W] (C : Plan W J K) (R : ℕ)

abbrev Test := ∀ j, Hash → Branch C j R → Prop

variable (D : Test C R) (j : J)

def retain (H : Hash) (u : Branch C j R) := if D j H u then child C j R H u else 0

def reject (H : Hash) (u : Branch C j R) := if D j H u then 0 else child C j R H u

theorem retain_nn (H : Hash) (u : Branch C j R) : 0 ≤ retain C R D j H u := by
  unfold retain
  split
  · exact child_nn ..
  · exact le_rfl

variable [Fintype K] (H : Hash)

def initial := ∑ u, retain C R D j H u

def lost := ∑ u, reject C R D j H u

theorem initial_partition :
    initial C R D j H + lost C R D j H = children C j R H := by
  rw [initial,lost,children,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold retain reject
  split <;> simp

theorem initial_bounds :
    0 ≤ initial C R D j H ∧ initial C R D j H ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun u _ => retain_nn ..),?_⟩
  have le : initial C R D j H ≤ children C j R H := by
    rw [←initial_partition C R D j H]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => ?_)
    unfold reject
    split
    · exact le_rfl
    · exact child_nn ..
  exact le.trans ((children_le C j R H).trans (bounds ..).2)

def neighbor (i : Fin (C.first j).width) :=
  avg fun d : Digest64 =>
    if QuadShell.draw d = QuadShell.draw (H ((C.first j).addr i)) then 0
    else initial C R D j (Function.update H ((C.first j).addr i) d)

theorem neighbor_bounds (i : Fin (C.first j).width) :
    0 ≤ neighbor C R D j H i ∧ neighbor C R D j H i ≤ 1 := by
  unfold neighbor
  constructor
  · refine avg_zero.symm.le.trans (avg_mono fun y => ?_)
    split
    · exact le_rfl
    · exact (initial_bounds ..).1
  · refine (avg_mono fun y => ?_).trans (avg_const 1).le
    split
    · exact zero_le_one
    · exact (initial_bounds ..).2

theorem discard (i : Fin (C.first j).width) :
    fiber (initial C R D j) ((C.first j).addr i) H ≤ neighbor C R D j H i + loss := by
  refine le_trans ?_ (add_le_add le_rfl (rare (H ((C.first j).addr i))))
  rw [fiber,neighbor,←avg_add]
  refine avg_mono fun y => ?_
  split
  · rw [zero_add]
    exact (initial_bounds ..).2
  · rw [add_zero]

/-- A conditional probability of obtaining the complete family at
the selected parent. S is one joint cap over all first coordinates. -/
def familyAt (S : ℕ) :=
  initial C R D j H * within S (neighbor C R D j H)

def parentCost := exposure (initial C R D j) (C.first j).addr

attribute [local irreducible] loss initial neighbor

theorem one_parent (S : ℕ) (sp : 0 < S) :
    avg (initial C R D j) ≤ (avg fun H => familyAt C R D j H S) +
      (loss + 1/(S:ℝ))*parentCost C R D j := by
  have bound := joint_lower (initial C R D j) (C.first j).addr (neighbor C R D j) loss S
    (fun G => (initial_bounds ..).1) (fun G i => neighbor_bounds ..)
    (fun G i => discard ..) loss_pos
  have spos : (0:ℝ) < S := Nat.cast_pos.mpr sp
  have id : (S:ℝ)*(1/S) = 1 := by field_simp
  have eq := congrArg (fun t : ℝ => t*parentCost C R D j) id
  apply le_of_mul_le_mul_left _ spos
  unfold familyAt
  unfold parentCost at *
  linarith only [bound,eq]

variable [Fintype J]

def childCharge := charge C.prover C.queries C.second C.pick
def firstCharge := ∑ j, parentCost C R D j
def childLoss := ∑ j, avg (lost C R D j)
def treeMass (S : ℕ) := ∑ j, avg (fun H => familyAt C R D j H S)

theorem child_partition :
    (∑ j, avg (initial C R D j)) + childLoss C R D =
      collected C.prover C.queries C.second C.pick R := by
  rw [←all_children,childLoss,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←avg_add]
  exact congrArg avg (funext (initial_partition C R D k))

theorem charges :
    firstCharge C R D ≤ ∑ j, ((C.first j).width:ℝ) ∧
    childCharge C ≤ ∑ q, ((C.second q).width:ℝ) :=
  ⟨Finset.sum_le_sum fun _ _ => exposure_le _ _,charge_le ..⟩

/-- Accurate charges include the cost of acquiring children of both
the initial measurement and the retained first-fold neighbors. -/
theorem collection (S : ℕ) (sp : 0 < S) (rp : 0 < R) :
    probability C.prover Qrom.xor C.queries (accepted C.pick) ≤
      treeMass C R D S + childLoss C R D +
        (loss + 1/(S:ℝ))*firstCharge C R D + (loss + 1/(R:ℝ))*childCharge C := by
  have firstBound := Finset.sum_le_sum (s := Finset.univ) fun i : J => fun _ =>
    one_parent C R D i S sp
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at firstBound
  have chargeBound := selected C.prover C.queries C.second C.pick R rp
  rw [←child_partition C R D] at chargeBound
  unfold childCharge firstCharge treeMass
  linarith only [chargeBound,firstBound]

end Cryptix.CertiAkita.Direct.Extract.Tree
