import CryptixProofs.CertiAkita.DirectForkTransferSwap

/-!
# Marking the anchor and the retained neighboring words

A missing event is evaluated on each word's own oracle. Within
one seed class, separate the eligible mass into clean and marked
parts, before integrating out any failed neighbor attempts.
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

def anyBad {W : Type} {a : Profile} (bad : W → Hash → Prop) : SelectedEvent W a :=
  fun d H w zs => bad w H ∨ ∃ i, bad (zs i).2 (replace H d i (zs i).1)

namespace Transfer

def clean {W : Type} (P bad : W → Hash → Prop) (w : W) (H : Hash) :=
  P w H ∧ ¬bad w H

def marked {W : Type} (P bad : W → Hash → Prop) (w : W) (H : Hash) :=
  P w H ∧ bad w H

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P bad : W → Hash → Prop) (H : Hash)

theorem anchor_clean (w : W) :
    anchor A Q (clean P bad) H w = if bad w H then 0 else anchor A Q P H w := by
  by_cases hit : bad w H
  · rw [ite_eq_left hit]
    by_contra nz
    exact (Extract.anchor_ok A Q _ H w nz).2 hit
  · rw [ite_eq_right hit]
    simp only [anchor,Cryptix.CertiFRI.Qrom.proj,clean,hit,not_false_eq_true,and_true]

theorem accept_partition :
    acceptAt A Q P H = acceptAt A Q (clean P bad) H + acceptAt A Q (marked P bad) H := by
  rw [← Extract.anchor_sum,← Extract.anchor_sum,← Extract.anchor_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [anchor_clean]
  by_cases hit : bad w H
  · rw [ite_eq_left hit,zero_add]
    simp only [anchor,Cryptix.CertiFRI.Qrom.proj,marked,hit,and_true]
  · rw [ite_eq_right hit]
    have empty : anchor A Q (marked P bad) H w = 0 := by
      by_contra nz
      exact hit (Extract.anchor_ok A Q _ H w nz).2
    rw [empty,add_zero]

theorem chance_partition (i : Index a) :
    chance A Q a d P H i = chance A Q a d (clean P bad) H i +
      chance A Q a d (marked P bad) H i := by
  rw [chance,chance,chance,← avg_add]
  refine congrArg avg (funext fun y => ?_)
  split
  · rw [zero_add]
  · exact accept_partition A Q P bad _

theorem chance_good_le (i : Index a) :
    chance A Q a d (clean P bad) H i ≤ chance A Q a d P H i := by
  rw [chance_partition A Q a d P bad H i]
  exact le_add_of_nonneg_right (chance_bounds ..).1

theorem chance_diff (i : Index a) :
    chance A Q a d P H i - chance A Q a d (clean P bad) H i ≤
      fiber (acceptAt A Q (marked P bad)) (addr d i) H := by
  rw [chance_partition A Q a d P bad H i,add_sub_cancel_left,chance,fiber]
  refine avg_mono fun y => ?_
  split
  · exact (Extract.bounds ..).1
  · exact le_rfl

theorem fresh_clean (i : Index a) (z : Digest64 × W) :
    fresh A Q a d (clean P bad) H i z =
      if bad z.2 (replace H d i z.1) then 0 else fresh A Q a d P H i z := by
  rw [fresh,fresh,anchor_clean]
  split_ifs <;> first | rfl | rw [zero_div]

end Transfer
end Cryptix.CertiAkita.Direct.Fork.Tail
