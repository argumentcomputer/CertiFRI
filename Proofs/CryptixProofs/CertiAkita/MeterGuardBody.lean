import CryptixProofs.CertiAkita.MeterGuardOutput
import CryptixProofs.CertiAkita.MeterCompileGuarded

/-!
# A protected APQ2 processor

The packet occupies its old wires beneath the guard. The old body can
only observe its own register. All packet and other original wires have
their original values at the start of the protected suffix. The two
fresh controls are outside the key, reply, packet and result buses.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Guard

open Compile Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)

variable {X Y α : Type} [Fintype X] [Fintype Y] {k : ℕ}
  {F : Format X Y (Word (k*9)) α}

def extend (B : Body k F) : Body k F where
  width := B.width + 2
  packet := B.packet.trans (place B.width)
  bus := bus B.bus
  output := output B.output
  code := protect B.output B.code

theorem overhead (B : Body k F) :
    (extend B).width = B.width + 2 ∧
    (extend B).code.length = B.code.length + 2*sites B.code + 2*F.result.width :=
  ⟨rfl,protect_length B.output B.code⟩

theorem separate (B : Processor) :
    Front.Disjoint (extend B).packet (control B.width) :=
  fun p => safe (B.packet p)

variable (B : Processor)

def guardedMemory (bs : ByteArray) :=
  Front.afterGuard (extend B) (control B.width) bs

attribute [local irreducible] Compile.Test.code Front.labels Command.run BitOp.run

theorem low_front {n : ℕ} (out : Packet.Wires (n+2) cap) (m : Word (n+2)) :
    low (Front.run out (control n) m) = low m := by
  unfold Front.run Front.code
  funext i
  exact (control n).unchanged m (out (323,0)) (Front.labels out) (safe i)

theorem low_guarded (bs : ByteArray) :
    low (guardedMemory B bs) = load B.packet (Packet.bit bs) (fun _ => false) := by
  let out := B.packet.trans (place B.width)
  let m := load out (Packet.bit bs) (fun _ => false)
  exact (low_front out m).trans (low_load B.packet (Packet.bit bs) (fun _ => false))

theorem frame_memory (bs : ByteArray) (fit : bs.size ≤ cap) :
    Packet.Emits (extend B).packet (guardedMemory B bs) bs :=
  (Front.clean (separate B) (bs := bs)
    (m := load (extend B).packet (Packet.bit bs) (fun _ => false))
    ⟨fit,fun p => load_at _ _ _ p⟩).1

theorem zero_code : Ports.result.code none = some (fun _ => false) := rfl

theorem inactive (bs : ByteArray) (H : Public.Hash)
    (off : guardedMemory B bs (control B.width).flag = false) :
    Front.Implements (extend B) (guardedMemory B bs) H (.pure none) := by
  obtain ⟨u,run,log,z,_⟩ := reject B.output Ports B.bus H B.code off
  refine ⟨u,run,log,?_⟩
  change Ports.result.code none = some (u.memory ∘ output B.output)
  rw [z,zero_code]

theorem active {bs : ByteArray} (H : Public.Hash)
    (on : guardedMemory B bs (control B.width).flag = true)
    (script : Sequence.Comp Public.Domain (Option Pinned.MatrixWitness.Witness))
    (ok : ∃ u, B.exec bs H = some u ∧ u.log = OracleReplay.trace H script ∧
      Ports.result.code (script.run H) = some (u.memory ∘ B.output)) :
    Front.Implements (extend B) (guardedMemory B bs) H script := by
  obtain ⟨u,run,log,out⟩ := ok
  have start : Command.run Ports B.bus H B.code (low (guardedMemory B bs)) = some u := by
    rw [low_guarded]
    exact run
  obtain ⟨v,done,entries,same,_⟩ := pass B.output Ports B.bus H on start
  exact ⟨v,done,entries.trans log,out.trans (congrArg some same.symm)⟩

end Cryptix.CertiAkita.Meter.Guard
