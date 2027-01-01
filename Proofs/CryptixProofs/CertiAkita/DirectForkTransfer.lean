import CryptixProofs.CertiAkita.DirectForkTransferJointFixed

/-!
# Missing events on an adaptively selected neighbor family

The seed is computed afresh from each measured word and oracle.
Requiring it to match the anchor partitions the marked marginal
by that very same selector. Summing the fixed-seed estimates
therefore charges the ordinary probability of the missing event
once for the anchor and once per live block.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

open Shallow.ShellJoint (fiber)
open Shallow.ShellAdvantage.Shared
  (occupation average_fiber spent spent_geometric exchange_sum unrestricted delay_nonneg)
open Shallow.ShellTicket (avg_scale)
open Extract.Tree (spent_nn limited lost_mass usable)
open Extract (anchor acceptAt)

open Cryptix.CertiFRI.Qrom (measProb_mono)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)
    (bad : W → Hash → Prop)

private theorem marked_partition :
    (∑ d, probability A xor Q (Transfer.marked (atSeed seed P d) bad)) =
      probability A xor Q (fun w H => P w H ∧ bad w H) := by
  rw [selected_probability A Q seed (fun w H => P w H ∧ bad w H)]
  refine Finset.sum_congr rfl fun d _ => congrArg (probability A xor Q) ?_
  funext w H
  simp only [Transfer.marked,atSeed,and_assoc,and_comm,and_left_comm]

theorem transfer_marked :
    selectedMass A Q a seed P R (anyBad bad) ≤
      ((width a : ℝ)+1) * probability A xor Q (fun w H => P w H ∧ bad w H) +
        Extract.loss * selectedOccupied A Q a seed P := by
  have fixed := Finset.sum_le_sum (s:=Finset.univ) fun d _ =>
    transfer_fixed A Q a d (atSeed seed P d) R bad
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,marked_partition] at fixed
  exact fixed

private theorem weaken {U V : W → Hash → Prop} (imp : ∀ w H, U w H → V w H) :
    probability A xor Q U ≤ probability A xor Q V := by
  unfold probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => measProb_mono ?_ _)
    (by positivity)
  exact fun _ hit => imp _ H hit

theorem transfer :
    selectedMass A Q a seed P R (anyBad bad) ≤
      ((width a : ℝ)+1) * probability A xor Q bad +
        Extract.loss * selectedOccupied A Q a seed P := by
  refine (transfer_marked A Q a seed P R bad).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  exact weaken A Q fun _ _ hit => hit.2

/-- Pricing retry exhaustion and a missing family member jointly charges
the repeated-draw term only once. -/
theorem transfer_clean (pos : 0 < R) :
    probability A xor Q P ≤
      selectedMass A Q a seed P R (fun d H w zs => ¬anyBad bad d H w zs) +
      ((width a : ℝ)+1) * probability A xor Q bad + selectedAllowance A Q a seed P R := by
  have fixed := Finset.sum_le_sum (s:=Finset.univ) fun d _ =>
    Transfer.joint_fixed A Q a d (atSeed seed P d) bad R pos
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    marked_partition,← selected_probability] at fixed
  refine fixed.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) le_rfl)
  exact weaken A Q fun _ _ hit => hit.2

theorem transfer_joint (pos : 0 < R) :
    probability A xor Q P - selectedNeighbors A Q a seed P R +
      selectedMass A Q a seed P R (anyBad bad) ≤
      ((width a : ℝ)+1) * probability A xor Q bad + selectedAllowance A Q a seed P R := by
  have move (f b c x y : ℝ) (ok : f ≤ c+x+y) : f - (b+c) + b ≤ x+y := by
    linarith only [ok]
  rw [selected_split A Q a seed P R (anyBad bad)]
  exact move _ _ _ _ _ (transfer_clean A Q a seed P R bad pos)

end Cryptix.CertiAkita.Direct.Fork.Tail
