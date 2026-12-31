import CryptixProofs.CertiAkita.ShellAdvantageOutput

/-!
# Physical implementation of a fresh packet trial

The prover runs from its initial state on either the original table
or a single-entry substitution. Measure the complete output register
once, check its site and run the ordinary classical proof verifier on
that packet. All queries, including the verifier's adaptive reads,
can be issued to the original scalar oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint ShellCost
open ShellTicket (keys)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiFRI.Qrom (proj sqNorm)
open Qrom.Reprogram (euclidean euclidean_sq)
open OracleReplay (trace trace_length_le)
open scoped Classical

variable {p : Plan} {B W α : Type}

def supplied (c : Change p) (k : Key p) (a : Digest64) : Digest64 :=
  match c with
  | none => a
  | some (x,d) => if k = address p x then d else a

def reroute (c : Change p) : ScalarProgram p α → ScalarProgram p α
  | .pure a => .pure a
  | .queryBind k next =>
    .queryBind k fun a => reroute c (next (supplied c k a))

theorem read_supplied (H : ShellTicket.Table p) (c : Change p) (k : Key p) :
    supplied c k (keys p H k) = keys p (oracle H c) k := by
  rcases c with _ | ⟨x,d⟩
  · rfl
  · rw [oracle,ShellTicket.keys_update,ShellTicket.refresh,supplied]
    by_cases eq : k = address p x
    · rw [eq,ite_eq_left rfl,Function.update_self]
    · rw [ite_eq_right eq,Function.update_of_ne eq]

theorem reroute_run (H : ShellTicket.Table p) (c : Change p) (a : ScalarProgram p α) :
    (reroute c a).run (keys p H) = a.run (keys p (oracle H c)) := by
  induction a with
  | pure => rfl
  | queryBind k next ih =>
    rw [reroute,OracleComp.run_queryBind,OracleComp.run_queryBind,read_supplied]
    exact ih _

theorem reroute_budget (c : Change p) (a : ScalarProgram p α)
    {n : ℕ} (h : a.QueryBound n) : (reroute c a).QueryBound n := by
  induction a generalizing n with
  | pure => exact OracleComp.queryBound_pure ..
  | queryBind k next ih =>
    cases n with
    | zero => exact h.elim
    | succ n => exact fun _ => ih _ (h _)

variable [Fintype W] (F : Family p B W) (H : ShellTicket.Table p) (c : Change p)
  (w : Packet p W)

def observe : Script p W W :=
  .seq (.gates (Circuit.steps (gate F.prover) c 0 F.Q)) (.select (fun x => x = w))

theorem physical : Realizes p (observe F c w) F.Q := by
  have ok := (observe F c w).realizes
  simpa only [observe,Script.calls,Circuit.steps_calls,Nat.add_zero] using ok

theorem readout :
    ‖(observe F c w).eval H (euclidean F.prover.init)‖^2 =
      ‖finalState F (oracle H c) w‖^2 := by
  have finish := Qrom.Reprogram.full F.prover Qrom.xor (oracle H c) 0 F.Q
  rw [Nat.zero_add] at finish
  have run : (Circuit.steps (gate F.prover) c 0 F.Q).eval H (euclidean F.prover.init) =
      euclidean (finalState F (oracle H c)) :=
    (steps_eval F.prover H c 0 F.Q F.prover.init).trans (congrArg euclidean finish)
  rw [observe,Script.seq_apply,Script.eval,Script.eval,run,keep,euclidean_sq,sqNorm]
  rw [Finset.sum_eq_single w]
  · simp only [proj];rfl
  · intro b _ ne
    simp only [proj,ite_eq_right ne,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · exact fun no => False.elim (no (Finset.mem_univ _))

def passes (v : Site p) :=
  F.parent (F.packet w.2.2) = v ∧ (reroute c (F.ordinary (F.packet w.2.2))).run (keys p H) = true

theorem measured_anchor (v : Site p) (live : 0 < (F.rows v).m) :
    anchor F v (oracle H c) w =
      if passes F H c w v then ‖(observe F c w).eval H (euclidean F.prover.init)‖^2 else 0 := by
  rw [anchor,proj,readout]
  have agree : passes F H c w v ↔ F.indexed.event v w.2.2 (oracle H c) := by
    rw [passes,reroute_run,F.selected v live]
    rfl
  split
  · next yes => rw [ite_eq_left (agree.mpr yes)]
  · next no => rw [ite_eq_right (fun h => no (agree.mp h)),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

def calls :=
  (observe F c w).calls +
    (trace (keys p H) (reroute c (F.ordinary (F.packet w.2.2)))).length

theorem calls_le (cost : F.indexed.Budget) :
    calls F H c w ≤ F.Q + F.Nv := by
  have h : (F.ordinary (F.packet w.2.2)).QueryBound F.Nv := cost 0 _
  simp only [calls,observe,Script.calls,Circuit.steps_calls,Nat.add_zero]
  exact Nat.add_le_add_left (trace_length_le _ _ (reroute_budget c _ h)) _

end Cryptix.CertiAkita.Shallow.ShellAdvantage
