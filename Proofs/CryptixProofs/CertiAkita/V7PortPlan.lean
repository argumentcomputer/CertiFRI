import CryptixProofs.CertiAkita.V7PortInput
import CryptixProofs.CertiAkita.V7PortCost
import CryptixProofs.CertiAkita.V7BusWires

/-!
# Retargeting the recorded APQ2 processor to the tagged address bus

Only the first tag is used by the witness script. The adversary and
the computational premise can still use the entire address type.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Port

open Meter Meter.Compile Meter.Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {Z : Type} [Fintype Z] {z : ℕ} (inner : Z ↪ Word z)

attribute [local irreducible] Fin.append Compile.normalize Packet.Emits V7Bus.code BitOp.run

theorem adapt : V7Bus.Extension Ports (format inner) (z+1) where
  width := rfl
  key x i := by
    simp only [format]
    exact Fin.append_left (Ports.key x) (fun _ : Fin (z+1) => false) i
  pad x i := by
    simp only [format]
    exact Fin.append_right (Ports.key x) (fun _ : Fin (z+1) => false) i
  answer := rfl

variable (B : Processor)

def plan : Plan (format inner) where
  width := B.width + (z+1)
  capacity := cap
  input := input B (z+1)
  packet := positions B (z+1)
  output := V7Bus.wires (z+1) B.output
  bus := (adapt inner).bus B.bus
  prepare := normalize (positions B (z+1))
  code := V7Bus.code (z+1) B.code

theorem normalized (w : OutputWord (z+1)) :
    Packet.Emits (plan inner B).packet ((plan inner B).materialize w) (frame w) :=
  emitted inner B w

theorem measured_cost (A : Strategy Z (z+1)) :
    (A.portCost (format inner)).seq ((plan inner B).reserve 100) = cost B A :=
  account inner (plan inner B) B A rfl rfl (normalize_length (positions B (z+1)))
    (V7Bus.code_length (z+1) B.code)

end Cryptix.CertiAkita.V7.Port
