import CryptixProofs.CertiAkita.V7PinResidual
import CryptixProofs.CertiAkita.V7MainDrawReceipt

/-!
# Full-message paths for α and ζ

These are the physical paths for the one declared shard. The earlier
γ is reconstructed from the fixed complement using the digest just
read. There is no α in the bytes of the final absorption. Missing
proofs are handled by a total recording circuit and cannot witness an
accepted indexed shard.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PrefixChain

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom
open PinDraw (World Pre Valid)
open Qrom.Chain (Address Row)
open Physical (Key)
open DrawPins (Header Shard)
open MainDraw (alphaBytes zetaBytes)

variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)
  (a : Sponge.Attempt) (r : UInt64) (G : Side sys extra r) (F : Active sys extra)

def priorExt (t : UInt64) (d : Reply) :=
  ((prior sys extra outside r G t d).map V7Sample.model.symm).getD 0

def fourth (d : Reply) :=
  let y := priorExt sys extra outside r G 3 d
  let msg := (a.batch.proofs[0]?).map (alphaBytes y 0)
  put sys extra 3 (msg.getD ByteArray.empty) d

def fifth (d : Reply) :=
  put sys extra 4 ((a.batch.proofs[0]?).map zetaBytes |>.getD ByteArray.empty) d

def x₄ := fourth sys extra outside a r G (F (.inl (x₃ sys extra vk outside a r G F)))

def x₅ (G : Side sys extra 5) (F : Active sys extra) :=
  fifth sys extra a (F (.inl (x₄ sys extra vk outside a 5 G F)))

def steps₄ (G : Side sys extra 4) :=
  [first sys extra vk a,second sys extra a,third sys extra outside 4 G,fourth sys extra outside a 4 G]

def steps₅ (G : Side sys extra 5) :=
  [first sys extra vk a,second sys extra a,third sys extra outside 5 G,fourth sys extra outside a 5 G,
    fifth sys extra a]

theorem copied₄ (G : Side sys extra 4) :
    Chain.copied (prev sys extra) (steps₄ sys extra vk outside a G) := by
  intro f mem d
  simp only [steps₄,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact put_prev ..

theorem copied₅ (G : Side sys extra 5) :
    Chain.copied (prev sys extra) (steps₅ sys extra vk outside a G) := by
  intro f mem d
  simp only [steps₅,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact put_prev ..

structure Loaded (b : BatchBounds) (T : World sys extra) (hdr : Header) (π : Shard)
    : Prop extends Ready sys extra b vk outside a T where
  head : a.batch.preamble.headers[0]? = some hdr
  proof : a.batch.proofs[0]? = some π
  shape : Stark.shapeOk (Profile.capped sys) π = true

variable {sys extra vk outside a r G F} {b : BatchBounds} {hdr : Header} {π : Shard}

theorem Loaded.header {T : World sys extra} (ok : Loaded sys extra vk outside a b T hdr π) :
    HeaderOk (Profile.capped sys) b.toBounds hdr :=
  ok.valid.sizes.header hdr (Array.mem_of_getElem? ok.head)

theorem Loaded.fourth_fits {T : World sys extra} (ok : Loaded sys extra vk outside a b T hdr π)
    (γ : GoldilocksExt5) : (alphaBytes γ 0 π).size ≤ span sys extra - 72 := by
  have room := MainDraw.room (Profile.capped sys) extra
  have active := (MainDraw.active_count ok.shape).2
  rw [MainDraw.alpha_length,span]
  omega

theorem fifth_fits (sys : System5) (extra : ℕ) (π : Shard) :
    (zetaBytes π).size ≤ span sys extra - 72 := by
  have bound : 18037 ≤ span sys extra := WireHash.enough ..
  rw [MainDraw.zeta_length]
  omega

end Cryptix.CertiAkita.V7.PrefixChain
