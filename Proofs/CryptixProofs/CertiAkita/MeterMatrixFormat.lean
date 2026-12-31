import CryptixProofs.CertiAkita.MeterPorts
import CryptixProofs.CertiAkita.PairedFamilyKey

/-!
# Fixed matrix experiment formats

The original profile puts the branch personalization in front of the
query bytes. The public family also includes its 320-byte statement
label. Its common personalization is fixed by the oracle. Both address
formats preserve the length of the original input.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Matrix

open OuterAir.Paired Pinned.MatrixWitness
open Cryptix.CertiBlake2b (Digest64)

def pinnedPorts (n : ℕ) : Ports (Word n) :=
  ofBytes n 17717 Family.oldKey Family.oldKey_injective Family.oldKey_size

def publicPorts (n : ℕ) :
    Format (Family.Domain Public.Statement) Digest64 (Word n) (Option Witness) :=
  ofBytes n 18037 Family.serialize Family.serialize_injective Family.serialize_size

theorem pinned_key (n : ℕ) (x : Pinned.Domain) (i : Fin 17717 × Fin 9) :
    (pinnedPorts n).key x (finProdFinEquiv i) = Packet.bit (Family.oldKey x) i :=
  key_bit _ _ _ _ _ _ _

theorem public_key (n : ℕ) (x : Family.Domain Public.Statement) (i : Fin 18037 × Fin 9) :
    (publicPorts n).key x (finProdFinEquiv i) = Packet.bit (Family.serialize x) i :=
  key_bit _ _ _ _ _ _ _

theorem pinned_charges (n : ℕ) :
    (pinnedPorts n).keyWidth = 159453 ∧
    logWidth (pinnedPorts n).keyWidth Digest64 = 159966 ∧
    ioTicks (pinnedPorts n).keyWidth Digest64 = 319931 ∧
    (pinnedPorts n).result = output := by
  have h : (pinnedPorts n).keyWidth = 159453 := rfl
  rw [ioTicks,logWidth,h,answer_width]
  exact ⟨rfl,by decide,by decide,rfl⟩

theorem public_charges (n : ℕ) :
    (publicPorts n).keyWidth = 162333 ∧
    logWidth (publicPorts n).keyWidth Digest64 = 162846 ∧
    ioTicks (publicPorts n).keyWidth Digest64 = 325691 ∧
    (publicPorts n).result = output := by
  have h : (publicPorts n).keyWidth = 162333 := rfl
  rw [ioTicks,logWidth,h,answer_width]
  exact ⟨rfl,by decide,by decide,rfl⟩

/-- The public script reserves 100 calls, including space for the full
ordered log. The number of NAND, literal and conditional commands is
read directly from the supplied instruction lists. -/
theorem public_budget {n : ℕ} {packet : Word n → ByteArray}
    {process : Script (Family.Domain Public.Statement) Digest64 (Option Witness)}
    (M : Realization (publicPorts n) packet process 100)
    (A : Circuit (Family.Domain Public.Statement) Digest64 (Word n)) :
    let p := M.plan
    M.cost A =
      ⟨(162845 + n + A.tape.length + n) +
         ((p.width + n + p.prepare.length) +
          (p.width + 9*p.capacity + 16284600 + (p.code.length + 32569100) + 532483)),
       max (162845 + n)
         (max (n + p.width) (2*p.width + 162333 + 512 + 16284600 + 532483)),
       A.calls + 100⟩ := by
  intro p
  obtain ⟨key,log,io,result⟩ := public_charges n
  simp only [Realization.cost,Circuit.portCost,Plan.reserve,Plan.packetCost,
    Plan.processCost,Cost.seq,answer_width,word_width,result,width,p]
  rw [log,io,key]

end Cryptix.CertiAkita.Meter.Matrix
