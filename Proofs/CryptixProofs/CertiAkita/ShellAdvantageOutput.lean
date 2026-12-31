import CryptixProofs.CertiAkita.ShellAdvantageRate

/-!
# Reusing the checked joint processor after a whole-packet measurement

Each log records the original reply as its first response. The
second response comes from an independent fresh preparation with
one coordinate changed. The placeholder `none` in the slot field
means that the measured register is the final output. Only the
digests and replies enter the postprocessor.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (keys window)
open Fp128.UnitShell.Bind (boundedCheck)
open Cryptix.CertiFRI.Oracle.Program

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (v : Site p) (H : ShellTicket.Table p)

def reply (w : Packet p W) := F.response v (F.packet w.2.2)

def log (w : Packet p W) (z : Neighbors F v) : F.indexed.Log v :=
  fun i => (none,H (lane F v i),(z i).1,reply F v w,reply F v (z i).2)

private theorem valid {w : Packet p W} (live : 0 < (F.rows v).m)
    (yes : F.indexed.event v w.2.2 H) :
    let s := F.rows v
    boundedCheck (atSite p v) s.h (F.limits v) s.A s.images
      (F.indexed.base H v) (reply F v w) = true := by
  obtain ⟨chosen,ok⟩ := (F.selected v live _ _).mp yes
  have check := ((F.ordinary_iff ..).mp ok).2
  rw [chosen] at check
  exact check.2

theorem to_base (i : Fin (F.rows v).m) :
    change (F.indexed.base H v) i (H (lane F v i)) = F.indexed.base H v := by
  refine (F.indexed.change_eq H v i (H (lane F v i))).trans ?_
  rw [←ShellTicket.keys_update]
  unfold lane Machine.target
  rw [Function.update_eq_self]
  rfl

theorem to_fresh (i : Fin (F.rows v).m) (d : Cryptix.CertiBlake2b.Digest64) :
    change (F.indexed.base H v) i d = F.indexed.base (switch F v H i d) v := by
  refine (F.indexed.change_eq H v i d).trans ?_
  rw [←ShellTicket.keys_update]
  rfl

theorem checked {R : ℕ} {w : Packet p W} {z : Neighbors F v}
    (nz : mass F v H R w z ≠ 0) :
    let s := F.rows v
    Checked s.A s.images (F.indexed.base H v) (F.limits v) (entry ∘ log F v H w z) := by
  obtain ⟨anchorHit,hits⟩ := support F v H nz
  have start := accepted F v H anchorHit
  have all (i : Fin (F.rows v).m) := retained F v H i (hits i)
  refine ⟨(F.rows v).positive,fun i => (all i).1,?_⟩
  intro i side
  have live : 0 < (F.rows v).m := Nat.zero_lt_of_lt i.isLt
  cases side
  · change boundedCheck _ _ _ _ _
      (change (F.indexed.base H v) i (H (lane F v i))) (reply F v w) = true
    rw [to_base]
    exact valid F v H live start
  · change boundedCheck _ _ _ _ _
      (change (F.indexed.base H v) i (z i).1) (reply F v (z i).2) = true
    rw [to_fresh]
    exact valid F v _ live (all i).2

variable (R : ℕ)

def score (test : ShellTicket.Table p → F.indexed.Log v → Bool) :=
  avg fun G => ∑ w, ∑ z, mass F v G R w z * flag (test G (log F v G w z))

variable (L : ShellJoint.Layout (F.rows v))

def opened :=
  score F v R fun G a => ((F.indexed.process v L a).run (keys p G)).1.isSome

def invalid :=
  score F v R fun G a => ((F.indexed.process v L a).run (keys p G)).2.1.isSome

def conflict :=
  score F v R fun G a => ((F.indexed.process v L a).run (keys p G)).2.2.isSome

theorem partition :
    probability F v R = opened F v R L + invalid F v R L + conflict F v R L := by
  unfold probability obtained opened invalid conflict score
  rw [←avg_add,←avg_add]
  refine congrArg avg (funext fun G => ?_)
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [←mul_add,←mul_add]
  by_cases zero : mass F v G R w z = 0
  · rw [zero,zero_mul]
  have ok := L.checked (checked F v G zero)
  obtain ⟨sourceEq,badEq,conflictEq⟩ := F.indexed.output_flags v L (log F v G w z) G
  have eq : flag (F.indexed.recovered v L G (log F v G w z)) +
      flag (F.indexed.badDigits v L G (log F v G w z)) +
      flag (F.indexed.validates v L G (log F v G w z)) = 1 :=
    ShellJoint.partition ok L.positive L.room L.cover
  dsimp only
  rw [sourceEq,badEq,conflictEq,eq,mul_one]

end Cryptix.CertiAkita.Shallow.ShellAdvantage
