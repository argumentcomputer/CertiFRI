import CryptixProofs.CertiAkita.DirectForkTransfer
import CryptixProofs.CertiAkita.DirectForkMarginal

/-!
# Conditioning the transfer estimate on an anchor property

The property of the original word can depend on its oracle. It
does not constrain the neighboring preparations. The family is
tested only on supported outcomes with matching selected seeds.
The repeated-draw term covers both exhaustion and missing records.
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

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

theorem transfer_union (event left right : SelectedEvent W a)
    (cover : ∀ d H w zs, Supported a d P H w zs → Matching a seed d H w zs →
      event d H w zs → left d H w zs ∨ right d H w zs) :
    selectedMass A Q a seed P R event ≤
      selectedMass A Q a seed P R left + selectedMass A Q a seed P R right := by
  rw [selected_mass_weighted,selected_mass_weighted,selected_mass_weighted]
  unfold selectedWeighted
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← weighted_add]
  apply weighted_mono
  intro H w zs ok
  obtain ⟨accepted,same⟩ := (matched_iff ..).mp ok
  dsimp only
  split
  · next hit =>
    rcases cover d H w zs accepted same hit with l|r
    · rw [ite_eq_left l]
      split <;> norm_num
    · rw [ite_eq_left r]
      split <;> norm_num
  · split_ifs <;> norm_num

theorem transfer_conditioned (bad B : W → Hash → Prop) (test : SelectedEvent W a)
    (pos : 0 < R) (cover : ∀ d H w zs, Supported a d P H w zs → Matching a seed d H w zs →
      B w H → ¬anyBad bad d H w zs → test d H w zs) :
    probability A xor Q (fun w H => P w H ∧ B w H) ≤
      selectedMass A Q a seed P R test +
        (((width a : ℝ)+1) * probability A xor Q bad + selectedAllowance A Q a seed P R) := by
  have split := transfer_union A Q a seed P R (fun _ H w _ => B w H) test (anyBad bad)
    (fun d H w zs ok key hit => or_iff_not_imp_right.mpr (cover d H w zs ok key hit))
  have gap := (anchor_deficit A Q a seed P R B).2
  have charged := transfer_joint A Q a seed P R bad pos
  have combine (x y z g t c : ℝ) (h : x-y ≤ z) (k : y ≤ t+g) (l : z+g ≤ c) :
      x ≤ t+c := by linarith only [h,k,l]
  exact combine _ _ _ _ _ _ gap split charged

theorem transfer_outcomes (bad B : W → Hash → Prop) (test issue : SelectedEvent W a)
    (pos : 0 < R) (cover : ∀ d H w zs, Supported a d P H w zs → Matching a seed d H w zs →
      B w H → ¬anyBad bad d H w zs → test d H w zs ∨ issue d H w zs) :
    probability A xor Q (fun w H => P w H ∧ B w H) ≤
      selectedMass A Q a seed P R test + selectedMass A Q a seed P R issue +
        (((width a : ℝ)+1) * probability A xor Q bad + selectedAllowance A Q a seed P R) := by
  let union := fun d H w zs => test d H w zs ∨ issue d H w zs
  exact (transfer_conditioned A Q a seed P R bad B union pos cover).trans
    (add_le_add (transfer_union A Q a seed P R union test issue (fun _ _ _ _ _ _ hit => hit))
      le_rfl)

end Cryptix.CertiAkita.Direct.Fork.Tail
