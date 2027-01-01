import CryptixProofs.CertiAkita.DirectExtractTreeSwap

/-!
# Distribution of the run that expands retained positions only

The first-level waiting hazard is raw acceptance at the selected
parent. The success mass is the smaller event of a distinct shell
and a complete, accepted child. Thus an old slot or a failed child
aborts the run and consumes no further outer attempts.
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


variable {W J K : Type} [Fintype W] [Fintype K] (C : Plan W J K) (R : ℕ)
  (D : Test C R) (j : J) (H : Hash) {S : ℕ} (t : Record C R j S)

def pooled :=
  if count t.1 ≤ S then
    retain C R D j H t.2.1 *
      ∏ i, (1-hazard C j H i)^(t.1 i).val * fresh C R D j H i (t.2.2 i)
  else 0

omit [Fintype K] in
theorem hazard_bound (i : Fin (C.first j).width) : hazard C j H i ≤ 1 :=
  (avg_mono fun d => (bounds C.prover C.queries (parent C j)
    (Function.update H ((C.first j).addr i) d)).2).trans (avg_const 1).le

omit [Fintype K] in
theorem fresh_nn (i : Fin (C.first j).width) (z : Digest64 × Branch C j R) :
    0 ≤ fresh C R D j H i z := by
  unfold fresh
  dsimp only
  split
  · exact le_rfl
  · exact div_nonneg (retain_nn ..) (Nat.cast_nonneg _)

theorem pooled_bounds :
    0 ≤ pooled C R D j H t ∧ pooled C R D j H t ≤ mass C R D j H t := by
  unfold pooled mass
  split
  · have nn (i : Fin (C.first j).width) :
        0 ≤ (1-hazard C j H i)^(t.1 i).val * fresh C R D j H i (t.2.2 i) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (hazard_bound ..)) _) (fresh_nn ..)
    constructor
    · exact mul_nonneg (retain_nn ..) (Finset.prod_nonneg fun i _ => nn i)
    · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => nn i) ?_) (retain_nn ..)
      intro i _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (sub_nonneg.mpr (hazard_bound ..)) (sub_le_sub_left (le_hazard ..) _) _) (fresh_nn ..)
  · exact ⟨le_rfl,le_rfl⟩

theorem pooled_nested (nz : pooled C R D j H t ≠ 0) : Nested C R D j H t := by
  obtain ⟨low,high⟩ := pooled_bounds C R D j H t
  exact nested C R D j H t (ne_of_gt ((lt_of_le_of_ne low (Ne.symm nz)).trans_le high))

theorem pooled_law (S : ℕ) :
    efficientAt C R D j H S = ∑ r : Record C R j S, pooled C R D j H r := by
  rw [efficientAt,limited,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases ok : count d ≤ S
  · rw [Fintype.sum_prod_type]
    simp only [pooled,ite_eq_left ok]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,←initial]
    unfold usable
    have eq (i : Fin (C.first j).width) :
        (1-hazard C j H i)^(d i).val * neighbor C R D j H i =
          ∑ z, (1-hazard C j H i)^(d i).val * fresh C R D j H i z := by
      rw [←Finset.mul_sum,fresh_sum]
    simp_rw [eq]
    exact congrArg (initial C R D j H * ·)
      (Fintype.prod_sum (κ := fun _ : Fin (C.first j).width =>
        Digest64 × Branch C j R)
        (fun i z => (1-hazard C j H i)^(d i).val * fresh C R D j H i z))
  · simp only [pooled,ite_eq_right ok,Finset.sum_const_zero,mul_zero]

variable [Fintype J]

def firstCost := ∑ j, exposure (raw C j) (C.first j).addr

def efficientMass (S : ℕ) := ∑ j, avg (fun H => efficientAt C R D j H S)

def miss := ∑ j, avg (deficit C R D j)

theorem raw_all : (∑ j, avg (raw C j)) =
    probability C.prover Qrom.xor C.queries (accepted C.pick) := by
  rw [accepted_eq,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have all : raw C i = fun G =>
      ∑ k, acceptAt C.prover C.queries (indexed C.pick (i,k)) G :=
    funext (parent_eq C i)
  rw [all,exchange_sum]
  simp_rw [average_accept]

theorem miss_bound (rp : 0 < R) :
    miss C R D ≤ childLoss C R D + (loss+1/(R:ℝ))*childCharge C := by
  have split : miss C R D + ∑ i, avg (initial C R D i) =
      probability C.prover Qrom.xor C.queries (accepted C.pick) := by
    rw [miss,←Finset.sum_add_distrib,←raw_all]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←avg_add]
    exact congrArg avg (funext fun G => sub_add_cancel _ _)
  have step := selected C.prover C.queries C.second C.pick R rp
  rw [←child_partition C R D] at step
  unfold childCharge
  linarith only [step,split]

theorem aggregate (S : ℕ) (sp : 0 < S) {m : ℕ} (cap : ∀ i, (C.first i).width ≤ m) :
    probability C.prover Qrom.xor C.queries (accepted C.pick) ≤
      efficientMass C R D S + ((m:ℝ)+1) * miss C R D +
        (loss+1/(S:ℝ))*firstCost C := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i : J => fun _ =>
    lean_parent C R D i S sp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,raw_all] at h
  refine h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [miss,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr (cap i)) le_rfl) ?_
  exact avg_zero.symm.le.trans (avg_mono fun G => sub_nonneg.mpr (initial_le C R D i G))

theorem efficient (S : ℕ) (sp : 0 < S) (rp : 0 < R)
    {m : ℕ} (cap : ∀ i, (C.first i).width ≤ m) :
    probability C.prover Qrom.xor C.queries (accepted C.pick) ≤
      efficientMass C R D S + ((m:ℝ)+1) * (childLoss C R D + (loss+1/(R:ℝ))*childCharge C) +
        (loss+1/(S:ℝ))*firstCost C :=
  (aggregate C R D S sp cap).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (miss_bound C R D rp) (by positivity))) le_rfl)

end Cryptix.CertiAkita.Direct.Extract.Tree
