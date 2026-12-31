import CryptixProofs.CertiAkita.V7IndexPort

/-!
# Fixed register costs forced by the complete domain

Even if the two tags share more memory in another encoding, the key
port must distinguish the inner addresses. The hundred-call command
meter reserves the whole ordered log on every execution. The resulting
lower bounds concern this logical resource model only.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Index

open Meter
open Meter.Compile.APQ2 (Ports)
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Exec.Stark (maxWidthBound)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (sys : System5) (b : BatchBounds)

/-- The first suffix bit is the domain tag. The remaining bits are
the exact logical address. -/
theorem right_word (x : Checked.Index sys b) (i : Fin (width sys b + 1)) :
    (format sys b).key (.inr x) (Fin.natAdd Ports.keyWidth i) =
      Fin.cons (α := fun _ => Bool) true (encode sys b x) i := by
  change Port.encoding (embedding sys b) (.inr x) (Fin.natAdd Ports.keyWidth i) = _
  rw [Port.encoding,Fin.append_right]
  rfl

variable {W α : Type} [Fintype W]
  (F : Format (Combined.Domain sys b) Digest64 W α)

theorem port_min : 512 * (Sponge.chunks sys b + 1) ≤ F.keyWidth :=
  lower_bound sys b ⟨fun x => F.key (.inr x),fun _ _ eq => Sum.inr.inj (F.key.injective eq)⟩

variable {sys b F}
  {packet : W → ByteArray} {process : Script (Combined.Domain sys b) Digest64 α}
  (M : Realization F packet process 100)
  (A : Circuit (Combined.Domain sys b) Digest64 W)

theorem reservation :
    301 * F.keyWidth ≤ (M.cost A).time ∧ 101 * F.keyWidth ≤ (M.cost A).width := by
  simp only [Realization.cost,Circuit.portCost,Plan.reserve,Plan.packetCost,Plan.processCost,
    Cost.seq,ioTicks,logWidth]
  omega

theorem dynamic_reservation
    {D : Format (Combined.Domain sys dynamicBounds) Digest64 W α}
    {task : Script (Combined.Domain sys dynamicBounds) Digest64 α}
    (R : Realization D packet task 100) (adv : Circuit (Combined.Domain sys dynamicBounds) Digest64 W)
    (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (lfp : sys.fri.logFinalPolyLen = 8) :
    132996806656 ≤ (R.cost adv).time ∧ 44626835456 ≤ (R.cost adv).width := by
  have size := port_min sys dynamicBounds D
  rw [dynamic_chunks sys nc nw lfp] at size
  have h := reservation R adv
  omega

end Cryptix.CertiAkita.V7.Index
