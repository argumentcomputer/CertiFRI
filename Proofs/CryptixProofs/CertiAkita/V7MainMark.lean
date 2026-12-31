import CryptixProofs.CertiAkita.V7MainRead

/-!
# Recover the main predicates on the recorded chains

Every accepted witness fixes the context used to test its own
challenge through the parent keys stored before the target stream.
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

open Cryptix.CertiFRI.Oracle (FractionLE)

open DrawPins (Header Shard)

variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)
  (b : BatchBounds) (F : Active sys extra) (a : Sponge.Attempt) {hdr : Header} {π : Shard}
  (fixed : FixedKey.check (Profile.capped sys) b = true)
include fixed

theorem fourth_hit (G : Side sys extra 4) (P : BeforeAlpha → Fp5Model → Prop)
    (ok : Loaded sys extra vk outside a b (world sys extra 4 G F) hdr π)
    (bad : P (info sys extra vk outside a (world sys extra 4 G F) hdr π)
      (alpha sys extra vk outside a (world sys extra 4 G F) π)) :
    let t := Chain.book F (steps₄ sys extra vk outside a G) [] (G (seed sys extra 4))
    marked P (parse₄ sys extra vk outside G t.1) (fun j => F (.inr (((),t.2),j))) := by
  intro t
  exact ⟨_,_,ok.decode fixed (by decide) (by decide) (by decide),ok.alpha_read,bad⟩

theorem fifth_hit (G : Side sys extra 5) (P : BeforeZeta → Fp5Model → Prop)
    (ok : Loaded sys extra vk outside a b (world sys extra 5 G F) hdr π)
    (bad : P (info sys extra vk outside a (world sys extra 5 G F) hdr π,π.quotientCommit,
      alpha sys extra vk outside a (world sys extra 5 G F) π)
      (zeta sys extra vk outside a (world sys extra 5 G F) π)) :
    let t := Chain.book F (steps₅ sys extra vk outside a G) [] (G (seed sys extra 5))
    marked P (parse₅ sys extra vk outside G t.1) (fun j => F (.inr (((),t.2),j))) := by
  intro t
  exact ⟨_,_,ok.decode₅ fixed,ok.zeta_read,bad⟩

end Cryptix.CertiAkita.V7.PrefixChain
