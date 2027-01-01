import CryptixProofs.CertiAkita.DirectExtractRepeatDirect

/-!
# Signed fold inputs to the direct verifier

The two sets of physical lane addresses are disjoint. All algebra
and product arguments can be conditioned on their answers. This
parameter is internal to the proof. The byte reader specializes
it to BLAKE2b-512. The probability game supplies answers from the
same table that the adversary queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadShell (Challenge)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open DigitCheck (Edge)
open TraceLine (Hash)
open scoped Classical

def laneAddress (e : Edge) (d : Digest64) (i : ℕ) : Space :=
  ⟨Extract.label e,framed [d.toBytes,Fp128.le 8 i],by cases e <;> rfl,by
    rw [DigitCheck.frame_size,DigitCheck.frame_size,Digest64.toBytes_size,
      Fp128.le_size,DigitCheck.frame_nil]
    decide⟩

def signedRegion (z : Space) := ∃ e : Edge, z.personal = Extract.label e

/-- The executable addresses BLAKE2b with a personalization and message
pair. The QROM implementation uses their bounded physical address type. -/
class ShellTape (Key : outParam Type) where
  place : Edge → Digest64 → ℕ → Key
  answer : Key → Digest64

namespace ShellTape

abbrev ofHash (H : Hash) : ShellTape Space := ⟨laneAddress,H⟩

end ShellTape

namespace NativeTape
scoped instance fixed : ShellTape (ByteArray × ByteArray) where
  place e d i := (Extract.label e,framed [d.toBytes,Fp128.le 8 i])
  answer z := Cryptix.CertiBlake2b.hashWithPersonal z.1 z.2
end NativeTape

def readLane {Key : Type} [S : ShellTape Key] (e : Edge) (d : Digest64) (i : ℕ) :=
  QuadShell.draw (S.answer (S.place e d i))

theorem first_blake (d : Digest64) (i : ℕ) :
    @readLane _ NativeTape.fixed .first d i = lane d i := rfl

theorem second_blake (d : Digest64) (i : ℕ) :
    @readLane _ NativeTape.fixed .second d i = Second.lane d i := rfl

theorem actual_lane (H : Hash) (e : Edge) (d : Digest64) (i : ℕ) :
    @readLane _ (ShellTape.ofHash H) e d i = QuadShell.draw (H (laneAddress e d i)) := rfl

end Cryptix.CertiAkita.Direct.Product
