import CryptixProofs.CertiAkita.ShellAdvantagePhysical

/-!
# Calls of the fresh-neighbor experiment

After checking one original packet, the extractor knows its site. It
reads the original window once. Those digests serve as the first
challenges, supply the slot comparisons and complete the concrete
postprocessor. We charge even the attempts that could be skipped
after the first success at a coordinate. The cost is in scalar oracle
queries, without a runtime charge for arbitrary fixed unitaries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (readAll keys)
open Cryptix.CertiBlake2b (Digest64)
open Fp128.UnitShell (slot)
open Qrom.Reprogram (euclidean)
open OracleReplay (trace)
open scoped Classical

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (v : Site p) (L : ShellJoint.Layout (F.rows v))
  (H : ShellTicket.Table p) (w : Packet p W)

def cached :=
  readAll p (fun i => address p (lane F v i)) id

theorem cached_run :
    (cached F v).run (keys p H) = fun i => H (lane F v i) := by
  rw [cached,ShellTicket.readAll_run]
  exact funext fun _ => ShellTicket.at_lane ..

def makeLog (z : Neighbors F v) (ds : Fin (F.rows v).m → Digest64) : F.indexed.Log v :=
  fun i => (none,ds i,(z i).1,reply F v w,reply F v (z i).2)

theorem cached_log (z : Neighbors F v) :
    makeLog F v w z ((cached F v).run (keys p H)) = log F v H w z := by
  rw [cached_run]
  rfl

theorem cached_output (z : Neighbors F v) :
    let ds := (cached F v).run (keys p H)
    F.indexed.report v L (makeLog F v w z ds) (Vector.ofFn ds) =
      (F.indexed.process v L (log F v H w z)).run (keys p H) := by
  dsimp only
  rw [cached_log]
  refine Eq.trans ?_ (F.indexed.run v L (log F v H w z) H).symm
  rw [cached,ShellTicket.readAll_run]
  rfl

def trial (i : Fin (F.rows v).m) (z : Draw p W) : ℝ :=
  let c := some (lane F v i,z.1)
  let prior := (cached F v).run (keys p H)
  if slot (atSite p v) (prior i) = slot (atSite p v) z.1 then 0
  else (if passes F H c z.2 v then
    ‖(observe F c z.2).eval H (euclidean F.prover.init)‖^2 else 0) /
    Fintype.card Digest64

theorem trial_eq (i : Fin (F.rows v).m) (z : Draw p W) :
    trial F v H i z = kept F v H i z := by
  have live := Nat.zero_lt_of_lt i.isLt
  have h := measured_anchor F H (some (lane F v i,z.1)) z.2 v live
  dsimp only [trial]
  rw [cached_run,kept]
  split
  · rfl
  · exact congrArg (· / (Fintype.card Digest64 : ℝ)) h.symm

def freshCalls (R : ℕ) (logs : Fin R → Neighbors F v) :=
  calls F H none w + (trace (keys p H) (cached F v)).length +
    ∑ j : Fin R, ∑ i, calls F H (some (lane F v i,(logs j i).1)) (logs j i).2

theorem cost {k : ℕ} (width : (F.rows v).m ≤ k) (budget : F.indexed.Budget)
    (R : ℕ) (logs : Fin R → Neighbors F v) :
    freshCalls F v H w R logs ≤ (1+R*k)*(F.Q+F.Nv) + k := by
  have size : (trace (keys p H) (cached F v)).length = (F.rows v).m :=
    ShellCost.readAll_calls ..
  have cap := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      calls_le F H (some (lane F v i,(logs j i).1)) (logs j i).2 budget
  rw [freshCalls,size]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at cap
  refine le_trans (Nat.add_le_add (Nat.add_le_add (calls_le F H none w budget) width)
    (cap.trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_right _ width)))) ?_
  exact le_of_eq (by ring)

end Cryptix.CertiAkita.Shallow.ShellAdvantage
