import CryptixProofs.CertiAkita.V7PortPlan
import CryptixProofs.CertiAkita.V7Bus
import CryptixProofs.CertiAkita.AirSequence

/-!
# Lifting a packet script with its entire ordered trace

The original processor needs to implement only its untagged byte
semantics. The lift supplies the input stage, fresh wires, changed
query bus, ordered-log transport and resource bounds. A right-tag
query from the adversary is permitted at every step.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Port

open Meter Meter.Compile Meter.Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {Z : Type} [Fintype Z] {z : ℕ} (inner : Z ↪ Word z)

attribute [local irreducible] Command.run BitOp.run V7Bus.code Compile.normalize

variable (B : Processor) (script : APQ2.Request)
  (body : B.Realizes script)
  (w : OutputWord (z+1)) (H : Family.Domain Public.Statement ⊕ Z → Digest64)

theorem run :
    (plan inner B).run w H =
      Command.run (format inner) ((adapt inner).bus B.bus) H
        (V7Bus.code (z+1) B.code)
        (load (V7Bus.wires (z+1) B.packet) (Packet.bit (frame w)) (fun _ => false)) := by
  rw [Plan.run,Packet.only_packet (normalized inner B w)]
  rfl

include body in
theorem execute :
    ∃ t, (plan inner B).run w H = some t ∧
      t.log = OracleReplay.trace H (Sequence.move Sum.inl (script (frame w))) ∧
      (plan inner B).returns t ((Sequence.move Sum.inl (script (frame w))).run H) := by
  have fit : (frame w).size ≤ cap := (normalized inner B w).1
  obtain ⟨t,ok,entries,output⟩ := body (frame w) fit (H ∘ Sum.inl)
  obtain ⟨v,done,lo,_,log,_⟩ := (adapt inner).run_load B.bus H B.packet
    (Packet.bit (frame w)) (ops := B.code) (t := t) ok
  refine ⟨v,(run inner B w H).trans done,?_,?_⟩
  · rw [Sequence.move_trace,log,entries]
  · rw [Sequence.move_run]
    have eq : v.memory ∘ V7Bus.wires (z+1) B.output = t.memory ∘ B.output :=
      funext fun i => lo (B.output i)
    exact output.trans (congrArg some eq.symm)

def lift (body : B.Realizes script) (bound : ∀ b, (script b).QueryBound 100) :
    Realization (format inner) frame (fun b => Sequence.move Sum.inl (script b)) 100 where
  plan := plan inner B
  bounded := fun b => Sequence.move_cost _ _ (bound b)
  emits := normalized inner B
  executes := execute inner B script body

theorem bill (body : B.Realizes script) (bound : ∀ b, (script b).QueryBound 100)
    (A : Strategy Z (z+1)) :
    (lift inner B script body bound).cost A = cost B A :=
  measured_cost inner B A

end Cryptix.CertiAkita.V7.Port
