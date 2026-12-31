import Cryptix.CertiAkita.PairedPublicFixture
import CryptixProofs.CertiAkita.PairedPublicMeter

/-!
# The pinned APQ2 application of the adaptive theorem

The prover chooses every input byte. The policy checks the whole
claim and commitment before accepting a packet. The oracle program
equals the checked executable on the same bytes once the pinned
commitment is confirmed. Its event covers inconsistency with the
original grid even when the public arithmetic statement itself is true.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.PublicFixture

open Fp128
open FirstFold (Setup)
open Public (Domain Hash)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Circuit Cost Word Realization)
open Meter.Matrix (publicPorts Limit)
open scoped Classical

def permit (st : Public.Statement) := decide (st = expected)
def table : Public.Resolver := fun _ => grid Example.rows

theorem assigned {s : Setup} (pin : Example.pin? = some s) :
    Public.Assigned permit s table := by
  intro st ok
  have eq : st = expected := of_decide_eq_true ok
  subst st
  exact ((Example.pin_iff s).mp pin).2.symm

def fromPin (o : Option Setup) (bs : ByteArray) : Sequence.Comp Domain Bool :=
  match o with
  | none => .pure false
  | some s => Public.real permit s context bs

def program := fromPin Example.pin?

private theorem fromPin_cost (o : Option Setup) (bs : ByteArray) :
    (fromPin o bs).QueryBound 100 := by
  cases o with
  | none => exact Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure ..
  | some s => exact Public.real_cost ..

theorem program_cost (bs : ByteArray) : (program bs).QueryBound 100 :=
  fromPin_cost _ _

attribute [local irreducible] Example.pin? Fp128.setup? Public.parse?

theorem run_at {s : Setup} (pin : Example.pin? = some s) (bs : ByteArray) (H : Hash) :
    (program bs).run H = (Public.real permit s context bs).run H := by
  rw [program,pin]
  rfl

theorem specialize {s : Setup} (pin : Example.pin? = some s) (bs : ByteArray) :
    (program bs).run Family.concrete = verify bs := by
  rw [run_at pin,Public.real_concrete]
  change Public.verifyFor expected s context bs = _
  rw [verify,((Example.pin_iff s).mp pin).1]
  split
  · next h =>
    apply Bool.eq_false_iff.mpr
    intro pass
    obtain ⟨_,b,parsed⟩ := (Public.verifyFor_iff ..).mp pass
    exact (Nat.not_lt.mpr h) ((Public.parse_iff ..).mp parsed).1
  · rfl

/-- A direct view of the verifier's oracle experiment on an adversarial
byte string, including both the relation and the opening claim. -/
def Good (s : Setup) (bs : ByteArray) (H : Hash) : Prop :=
  Public.Recovered s context table bs H ∧ Public.Relation s context expected (grid Example.rows)

variable {W : Type} (frame : W → ByteArray) (s : Setup)

def failure (w : W) (H : Hash) :=
  (program (frame w)).run H = true ∧ ¬Good s (frame w) H

theorem wrong (pin : Example.pin? = some s) (w : W) (H : Hash) (bad : failure frame s w H) :
    Public.inaccurate permit s context table frame w H := by
  obtain ⟨ok,no⟩ := bad
  rw [run_at pin] at ok
  refine ⟨ok,fun valid => no ⟨valid,?_⟩⟩
  obtain ⟨_,st,b,parsed,allowed⟩ := (Public.real_iff ..).mp ok
  have same : st = expected := of_decide_eq_true allowed
  have rel := Public.recovered_relation s context table valid
  rw [Public.label,parsed,same] at rel
  exact rel

variable [Fintype W] (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

theorem reduction (pin : Example.pin? = some s) :
    Qrom.probability A Qrom.xor Q (failure frame s) ≤
      Qrom.probability A Qrom.xor Q (Public.found s context table frame) +
        21/256 * Pinned.target Q :=
  (Public.mono A Qrom.xor Q (fun w H h =>
    Public.authorized permit s context table frame (assigned pin) w H
      (wrong frame s pin w H h))).trans
    (Public.authenticated s context table frame A Q)

variable {n : ℕ} {input : Word n → ByteArray}
  (M : Realization (publicPorts n) input (Public.extract s context table) 100)
  (adv : Circuit Domain Digest64 (Word n))

theorem charged (pin : Example.pin? = some s) {cap : Cost} {ε : ℝ}
    (fits : (M.cost adv).Fits cap) (paid : Limit (publicPorts n) s cap ε) :
    adv.probability Qrom.xor (failure input s) ≤ ε + 21/256 * Pinned.target adv.calls :=
  (reduction input s adv.prover adv.calls pin).trans
    (add_le_add (Meter.Matrix.script_bound M adv fits paid) le_rfl)

theorem conditional (pin : Example.pin? = some s) {cap : Cost}
    (fits : (M.cost adv).Fits cap) (range : adv.calls + 101 ≤ 2^64)
    (paid : Limit (publicPorts n) s cap (235/256 * Pinned.target adv.calls)) :
    adv.probability Qrom.xor (failure input s) ≤ Pinned.target adv.calls ∧
      Pinned.target adv.calls ≤ 1/2^128 :=
  ⟨(charged s M adv pin fits paid).trans (le_of_eq (by ring)),
    Pinned.target_le _ range⟩

end Cryptix.CertiAkita.OuterAir.Paired.PublicFixture
