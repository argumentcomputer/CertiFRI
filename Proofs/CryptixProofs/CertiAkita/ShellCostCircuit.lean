import CryptixProofs.CertiAkita.ShellTicket

/-!
# Query circuits for a measured shell lane

A fixed gate is an arbitrary oracle-independent isometry equivalence.
A query acts on one lane and one digest, with an optional override at a
single public address. Composition and reversal expose the calls used
by an actual sequence of operations. This model counts oracle queries
only. It assigns no implementation time or width to arbitrary gates.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open Qrom.Reprogram
open scoped Classical

abbrev Change (p : Plan) := Option (Lane p × Digest64)
abbrev Vec (p : Plan) (W : Type) := Quantum.State (Register p W)
abbrev Iso (p : Plan) (W : Type) [Fintype W] := Vec p W ≃ₗᵢ[ℂ] Vec p W

variable {p : Plan} {W : Type} [Fintype W]

def oracle (H : ShellTicket.Table p) : Change p → ShellTicket.Table p
  | none => H
  | some (x,d) => Function.update H x d

def query (H : ShellTicket.Table p) : Iso p W := reversible _ (ask_unitary Qrom.xor H)

theorem query_apply (H : ShellTicket.Table p) (ψ : Vec p W) :
    query H ψ = euclidean (ask Qrom.xor H ψ.ofLp) := rfl

theorem query_self (H : ShellTicket.Table p) (ψ : Vec p W) : query H (query H ψ) = ψ := by
  have inv (d : Digest64) : Function.Involutive (Qrom.xor d).symm :=
    fun v => (Qrom.xor d).symm_apply_apply v
  ext t
  change ψ (t.1,(Qrom.xor (H t.1)).symm ((Qrom.xor (H t.1)).symm t.2.1),t.2.2) = ψ t
  rw [inv]

theorem query_symm (H : ShellTicket.Table p) : (query (W := W) H).symm = query H := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (query H).injective
  rw [LinearIsometryEquiv.apply_symm_apply,query_self]

inductive Circuit (p : Plan) (W : Type) [Fintype W] where
  | fixed (U : Iso p W)
  | call (change : Change p)
  | seq (first second : Circuit p W)

namespace Circuit

def calls : Circuit p W → ℕ
  | .fixed _ => 0
  | .call _ => 1
  | .seq a b => calls a + calls b

def eval (H : ShellTicket.Table p) : Circuit p W → Iso p W
  | .fixed U => U
  | .call c => query (oracle H c)
  | .seq a b => (eval H a).trans (eval H b)

def reverse : Circuit p W → Circuit p W
  | .fixed U => .fixed U.symm
  | .call c => .call c
  | .seq a b => .seq (reverse b) (reverse a)

theorem reverse_calls (c : Circuit p W) : c.reverse.calls = c.calls := by
  induction c with
  | fixed | call => rfl
  | seq a b ha hb => rw [reverse,calls,calls,ha,hb,Nat.add_comm]

theorem reverse_eval (H : ShellTicket.Table p) (c : Circuit p W) :
    eval H c.reverse = (eval H c).symm := by
  induction c with
  | fixed => rfl
  | call change => exact (query_symm (oracle H change)).symm
  | seq a b ha hb =>
    rw [reverse,eval,eval,ha,hb]
    rfl

/-- The same inverse circuit works on a vector after a projection.
This cancellation statement is restricted to an unchanged vector. -/
theorem undo (H : ShellTicket.Table p) (c : Circuit p W) (ψ : Vec p W) :
    eval H c.reverse (eval H c ψ) = ψ := by
  rw [reverse_eval,LinearIsometryEquiv.symm_apply_apply]

/-- One layer of unitary gates before each call, followed by the
terminal unitary. This form also covers zero verifier calls. -/
def steps (gate : ℕ → Iso p W) (change : Change p) (i : ℕ) : ℕ → Circuit p W
  | 0 => .fixed (gate i)
  | r+1 => .seq (.seq (.fixed (gate i)) (.call change)) (steps gate change (i+1) r)

theorem steps_calls (gate : ℕ → Iso p W) (change : Change p) (i r : ℕ) :
    (steps gate change i r).calls = r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [steps,calls,calls,calls,calls,ih]
    omega

end Circuit
end Cryptix.CertiAkita.Shallow.ShellCost
