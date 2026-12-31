import CryptixProofs.CertiAkita.V7MainTrace
import CryptixProofs.CertiAkita.V7MainDrawRead
import CryptixProofs.CertiAkita.V7MainRateContext

/-!
# Decode the data available before each of the last two field draws

The first four recorded keys fix the entire constraint predicate.
The next keyed input also gives the quotient root and the digest
indexing the now-frozen α stream. Successful recovery includes the
actual header, pin row and intermediate accumulators.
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

open PrefixPrice (physical)

abbrev BeforeAlpha := Pre × MainRate.Context
abbrev BeforeZeta := BeforeAlpha × Digest64 × Fp5Model

variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)
  (a : Sponge.Attempt) (r : UInt64) (G : Side sys extra r) (F : Active sys extra)

def decode (one two three four : Parent sys extra) : Option BeforeAlpha := do
  let (pre,pins,z) ← parse sys extra vk outside r G one two
  let hdr ← pre.headers[0]?
  let β ← prior sys extra outside r G 2 (prev sys extra three)
  let (γ,c,accs) ← MainDraw.readAlpha? four.2.val.2
  return (pre,⟨hdr,V7Sample.model.symm z,V7Sample.model.symm β,γ,pins.getD 0 #[],c,accs⟩)

def parse₄ (G : Side sys extra 4) : List (Parent sys extra) → Option BeforeAlpha
  | [four,three,two,one] => decode sys extra vk outside 4 G one two three four
  | _ => none

def parse₅ (G : Side sys extra 5) : List (Parent sys extra) → Option BeforeZeta
  | [five,four,three,two,one] => do
    let c ← decode sys extra vk outside 5 G one two three four
    let q ← MainDraw.readZeta? five.2.val.2
    let α ← prior sys extra outside 5 G 4 (prev sys extra five)
    return (c,q,α)
  | _ => none

def info (T : World sys extra) (hdr : Header) (π : Shard) : BeforeAlpha :=
  (a.batch.preamble,MainRate.ofShard (Profile.capped sys) vk a (physical sys extra outside T) 0 hdr π)

def alpha (T : World sys extra) (π : Shard) :=
  (DrawPins.main (Profile.capped sys) vk a (physical sys extra outside T) 0 π).alpha.toModel

def zeta (T : World sys extra) (π : Shard) :=
  (DrawPins.main (Profile.capped sys) vk a (physical sys extra outside T) 0 π).zeta.toModel

variable {sys extra vk outside a r G F} {b : BatchBounds} {hdr : Header} {π : Shard}

private theorem recover (x : GoldilocksExt5) :
    V7Sample.model.symm x.toModel = x := V7Sample.model.symm_apply_apply _

attribute [local irreducible] Physical.firstProgram DrawPins.main DrawPins.second DrawPins.third
  DrawPins.first MainDraw.readAlpha? MainDraw.readZeta?

theorem Loaded.decode (ok : Loaded sys extra vk outside a b (world sys extra r G F) hdr π)
    (fixed : FixedKey.check (Profile.capped sys) b = true)
    (ne₁ : 1 ≠ r) (ne₂ : 2 ≠ r) (ne₃ : 3 ≠ r) :
    PrefixChain.decode sys extra vk outside r G (x₁ sys extra vk a r G)
      (x₂ sys extra vk a r G F) (x₃ sys extra vk outside a r G F)
      (x₄ sys extra vk outside a r G F) = some (info sys extra vk outside a
        (world sys extra r G F) hdr π) := by
  rw [PrefixChain.decode,ok.toReady.parse ne₁ fixed,ok.toReady.prior_beta ne₂,
    ok.fourth_bytes ne₂ ne₃,MainDraw.read_alpha]
  simp only [data,bind,Option.bind_some,ok.head,PrefixPrice.z_eq,PrefixPrice.b_eq,recover]
  rfl

theorem Loaded.decode₅ {G : Side sys extra 5}
    (ok : Loaded sys extra vk outside a b (world sys extra 5 G F) hdr π)
    (fixed : FixedKey.check (Profile.capped sys) b = true) :
    parse₅ sys extra vk outside G [x₅ sys extra vk outside a G F,x₄ sys extra vk outside a 5 G F,
      x₃ sys extra vk outside a 5 G F,x₂ sys extra vk a 5 G F,x₁ sys extra vk a 5 G] =
      some (info sys extra vk outside a (world sys extra 5 G F) hdr π,π.quotientCommit,
        alpha sys extra vk outside a (world sys extra 5 G F) π) := by
  have last : (x₅ sys extra vk outside a G F).2.val.2 = zetaBytes π :=
    (Key.absorb.inj ok.fifth_key).2.2
  rw [parse₅,ok.decode fixed (by decide) (by decide) (by decide),last,MainDraw.read_zeta,
    ok.prior_alpha]
  rfl

end Cryptix.CertiAkita.V7.PrefixChain
