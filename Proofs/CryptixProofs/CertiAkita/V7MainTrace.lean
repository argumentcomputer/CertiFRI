import CryptixProofs.CertiAkita.V7MainChain

/-!
# Physical identities for the main challenge labels

The absorbed preimage of α contains γ, the shard index, the stage-two
digest and every accumulator. The absorbed preimage of ζ is the
quotient root alone after its round and state header. The earlier
challenge stream used to rebuild the input of either round is disjoint
from the targeted one.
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

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {a : Sponge.Attempt} {r : UInt64}
  {G : Side sys extra r} {F : Active sys extra} {hdr : Header} {π : Shard}

section Main
variable (ok : Loaded sys extra vk outside a b (world sys extra r G F) hdr π)
  (second : 2 ≠ r) (third : 3 ≠ r)
include ok second third

theorem Loaded.prior_gamma :
    priorExt sys extra outside r G 3 (F (.inl (x₃ sys extra vk outside a r G F))) =
      DrawPins.third (Profile.capped sys) vk a (physical sys extra outside (world sys extra r G F)) := by
  have h := (LookupDraw.lookup_size (transcript sys extra r outside G F)
    (Profile.capped sys) vk a ok.live ok.nonempty).2
  rw [ok.toReady.third_digest second] at h
  let x := DrawPins.third (Profile.capped sys) vk a (physical sys extra outside (world sys extra r G F))
  have read : prior sys extra outside r G 3 (F (.inl (x₃ sys extra vk outside a r G F))) =
      some (V7Sample.model x) := (prior_eq _ _ _ _ _ F third _).trans h
  simp only [priorExt,read,Option.map_some,Equiv.symm_apply_apply,Option.getD_some,x]

theorem Loaded.fourth_key :
    parent sys extra (x₄ sys extra vk outside a r G F) =
      MainDraw.alphaKey (transcript sys extra r outside G F) (Profile.capped sys) vk a 0 π := by
  rw [x₄,fourth,ok.proof,ok.prior_gamma second third]
  simp only [Option.map_some,Option.getD_some]
  rw [put_parent _ _ _ (ok.fourth_fits _),MainDraw.alphaKey,ok.toReady.third_digest second]
  rfl

theorem Loaded.fourth_digest :
    transcript sys extra r outside G F
        (MainDraw.alphaKey (transcript sys extra r outside G F) (Profile.capped sys) vk a 0 π) =
      toP3Digest (F (.inl (x₄ sys extra vk outside a r G F))) := by
  rw [←ok.fourth_key second third]
  exact on_image sys extra r outside G F (.inl _)

theorem Loaded.fourth_bytes :
    (x₄ sys extra vk outside a r G F).2.val.2 =
      alphaBytes (DrawPins.third (Profile.capped sys) vk a
        (physical sys extra outside (world sys extra r G F))) 0 π :=
  (Key.absorb.inj (ok.fourth_key second third)).2.2

end Main

theorem Loaded.alpha_read {G : Side sys extra 4}
    (ok : Loaded sys extra vk outside a b (world sys extra 4 G F) hdr π) :
    field (reply sys extra F (x₄ sys extra vk outside a 4 G F)) =
      some (DrawPins.main (Profile.capped sys) vk a (physical sys extra outside
        (world sys extra 4 G F)) 0 π).alpha.toModel := by
  let H := physical sys extra outside (world sys extra 4 G F)
  let T := transcript sys extra 4 outside G F
  have draw : OpeningDraw.read41 (OpeningDraw.short
      (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T (Profile.capped sys) vk a 0 π)))) =
      some (DrawPins.main (Profile.capped sys) vk a H 0 π).alpha.toModel :=
    (MainDraw.draws41 (Profile.capped sys) vk a H 0 π ok.live ok.nonempty).1
  unfold T at draw
  rw [ok.fourth_digest (by decide) (by decide),short] at draw
  exact draw

section Fifth

variable {G : Side sys extra 5}
  (ok : Loaded sys extra vk outside a b (world sys extra 5 G F) hdr π)
include ok

theorem Loaded.fifth_key :
    parent sys extra (x₅ sys extra vk outside a G F) =
      MainDraw.zetaKey (transcript sys extra 5 outside G F) (Profile.capped sys) vk a 0 π := by
  rw [x₅,fifth,ok.proof,Option.map_some,Option.getD_some,put_parent _ _ _ (fifth_fits ..),
    MainDraw.zetaKey,ok.fourth_digest (by decide) (by decide)]
  rfl

theorem Loaded.prior_alpha :
    prior sys extra outside 5 G 4 (prev sys extra (x₅ sys extra vk outside a G F)) =
      some (DrawPins.main (Profile.capped sys) vk a
        (physical sys extra outside (world sys extra 5 G F)) 0 π).alpha.toModel := by
  let H := physical sys extra outside (world sys extra 5 G F)
  let T := transcript sys extra 5 outside G F
  have draw : OpeningDraw.read (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T
      (Profile.capped sys) vk a 0 π))) =
      some (DrawPins.main (Profile.capped sys) vk a H 0 π).alpha.toModel :=
    (MainDraw.draws (Profile.capped sys) vk a H 0 π ok.live ok.nonempty).1
  unfold T at draw
  rw [ok.fourth_digest (by decide) (by decide)] at draw
  rw [prior_eq _ _ _ _ _ F (by decide),x₅,fifth,put_prev]
  exact draw

theorem Loaded.zeta_read :
    field (reply sys extra F (x₅ sys extra vk outside a G F)) =
      some (DrawPins.main (Profile.capped sys) vk a (physical sys extra outside
        (world sys extra 5 G F)) 0 π).zeta.toModel := by
  let H := physical sys extra outside (world sys extra 5 G F)
  let T := transcript sys extra 5 outside G F
  have draw : OpeningDraw.read41 (OpeningDraw.short
      (LookupDraw.streamAt T 5 (T (MainDraw.zetaKey T (Profile.capped sys) vk a 0 π)))) =
      some (DrawPins.main (Profile.capped sys) vk a H 0 π).zeta.toModel :=
    (MainDraw.draws41 (Profile.capped sys) vk a H 0 π ok.live ok.nonempty).2
  unfold T at draw
  have last := on_image sys extra 5 outside G F (.inl (x₅ sys extra vk outside a G F))
  change transcript sys extra 5 outside G F (parent sys extra _) = _ at last
  rw [←ok.fifth_key,last,short] at draw
  exact draw

end Fifth
end Cryptix.CertiAkita.V7.PrefixChain
