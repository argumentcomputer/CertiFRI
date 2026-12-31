import CryptixProofs.CertiAkita.ShellJointOutcome

/-!
# Materializing all three outcomes

One scalar read of the original window suffices after recording the
answers. The response differences use the first failing index in a
public order. A reported matrix witness is checked on the same rows
as the transcript, with the same bound as the quantitative theorem.
-/

namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128 Fp128.UnitShell
open Fp128.UnitShell.Recover (Digests)

variable {u : Profile} {h m b r : ℕ}
  (radius depth : ℕ) (A : RingMatrix q (h*u.d) r (depth*b))
  (base : Digests m) (ht : ℕ) (t : Transcript u h m (depth*b))

def bad? : Option (Fin m) :=
  (List.finRange m).find? (fun i => !Bind.recoded radius depth ((blocks t).get i))

def indices (m : ℕ) :=
  (List.finRange m).flatMap fun i => [(i,false),(i,true)]

def culprit? : Option (Fin m × Bool) :=
  if canonical radius depth (blocks t) then
    (indices m).find? fun k => Bind.validate A (ht + Bind.foldHeight u m radius)
      (difference base t k.1 k.2)
  else none

def witness? : Option (Bind.Witness (h*u.d) (depth*b)) :=
  (culprit? radius depth A base ht t).map fun k => difference base t k.1 k.2

attribute [local irreducible] Bind.recoded Bind.validate Bind.difference Recover.fold

theorem bad_iff : (bad? radius depth t).isSome = (!canonical radius depth (blocks t)) := by
  rw [Bool.eq_iff_iff,bad?,List.find?_isSome,canonical,Bool.not_eq_true',decide_eq_false_iff_not]
  simp only [List.mem_finRange,true_and,Bool.not_eq_true']
  push Not
  simp only [Bool.eq_false_iff]

theorem recoding_failed {i : Fin m} (yes : bad? radius depth t = some i) :
    Bind.recoded radius depth ((blocks t).get i) = false := by
  have hit := List.find?_some yes
  simpa only [Bool.not_eq_true'] using hit

theorem all_indices (i : Fin m) (s : Bool) : (i,s) ∈ indices m := by
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange i,by cases s <;> simp⟩

theorem witness_iff :
    (witness? radius depth A base ht t).isSome = conflict radius depth A base ht t := by
  rw [witness?,Option.isSome_map,culprit?,conflict]
  split
  · next yes =>
    rw [yes,Bool.true_and,Bool.eq_iff_iff,List.find?_isSome,decide_eq_true_eq]
    exact ⟨fun ⟨k,_,hit⟩ => ⟨k.1,k.2,hit⟩,fun ⟨i,s,hit⟩ => ⟨(i,s),all_indices i s,hit⟩⟩
  · next no => rw [Bool.eq_false_iff.mpr no,Bool.false_and];rfl

theorem witness_valid {w : Bind.Witness (h*u.d) (depth*b)}
    (yes : witness? radius depth A base ht t = some w) :
    (∃ i s, w = difference base t i s) ∧
    Bind.validate A (ht + Bind.foldHeight u m radius) w = true ∧
    Bind.Relation A (ht + Bind.foldHeight u m radius) w := by
  obtain ⟨k,found,rfl⟩ := Option.map_eq_some_iff.mp yes
  unfold culprit? at found
  split at found
  · have hit := List.find?_some found
    exact ⟨⟨k.1,k.2,rfl⟩,hit,(Bind.validate_iff ..).mp hit⟩
  · cases found

noncomputable section
namespace Machine

open ShellTicket ShellCost
open OracleReplay (trace)

variable {p : Plan} {B W : Type} [Fintype W]
  (M : Machine p B W) (v : Site p) (L : Layout (M.rows v)) (a : M.Log v)

def report (base : Digests (M.rows v).m) :=
  let t := L.view (entry ∘ a)
  (recover? L.radius L.depth L.matrix (M.rows v).images base (M.limits v) t,
    bad? L.radius L.depth t,witness? L.radius L.depth L.matrix base (M.limits v) t)

def process :=
  readAll p (fun i => address p (M.target v i)) fun ds => M.report v L a (Vector.ofFn ds)

theorem run (H : ShellTicket.Table p) :
    (M.process v L a).run (keys p H) = M.report v L a (M.base H v) := by
  rw [process,readAll_run]
  rfl

theorem output_flags (H : ShellTicket.Table p) :
    let res := (M.process v L a).run (keys p H)
    res.1.isSome = M.recovered v L H a ∧ res.2.1.isSome = M.badDigits v L H a ∧
      res.2.2.isSome = M.validates v L H a := by
  rw [run]
  exact ⟨rfl,bad_iff ..,witness_iff ..⟩

theorem process_calls (H : ShellTicket.Table p) :
    (trace (keys p H) (M.process v L a)).length = (M.rows v).m :=
  readAll_calls ..

def trialCalls (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q) :=
  let x := M.target v i
  let out := fun _ : Cryptix.CertiBlake2b.Digest64 => M.value x
  if M.restore then
    (runBoth M.packet (M.choose x.2) (M.test x.2) out M.prover M.Q M.Nv z.1 x
      (entry z).d (entry z).e (entry z).a (entry z).b).calls
  else
    (runLast M.packet (M.choose x.2) (M.test x.2) out M.prover M.Q M.Nv z.1 x
      (entry z).d (entry z).e (entry z).a (entry z).b).calls

theorem trial_le (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q) :
    M.trialCalls v i z ≤ (if M.restore then 4 else 3) * (M.Q + M.Nv) := by
  let x := M.target v i
  let out := fun _ : Cryptix.CertiBlake2b.Digest64 => M.value x
  dsimp only [trialCalls]
  split
  · exact (runBoth_calls M.packet (M.choose x.2) (M.test x.2) out M.prover M.Q M.Nv z.1 x
      (entry z).d (entry z).e (entry z).a (entry z).b).le.trans (full_le ..)
  · exact (runLast_calls M.packet (M.choose x.2) (M.test x.2) out M.prover M.Q M.Nv z.1 x
      (entry z).d (entry z).e (entry z).a (entry z).b).le.trans (terminal_le ..)

/-- Charge every attempted trial, including failures and unused
slots after an early success. This counts scalar oracle calls only. -/
theorem calls (H : ShellTicket.Table p) (R : ℕ) (logs : Fin R → M.Log v) :
    (∑ k : Fin R, ∑ i, M.trialCalls v i (logs k i)) +
      (trace (keys p H) (M.process v L a)).length ≤
      R * ((M.rows v).m * ((if M.restore then 4 else 3) * (M.Q + M.Nv))) + (M.rows v).m := by
  rw [process_calls]
  apply Nat.add_le_add_right
  have le := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => M.trial_le v i (logs k i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using le

end Machine
end
end Cryptix.CertiAkita.Shallow.ShellJoint
