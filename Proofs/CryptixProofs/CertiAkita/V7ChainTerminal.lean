import CryptixProofs.CertiAkita.V7ChainRead

/-!
# Replay the two terminal lookup challenges at their physical labels

On the path ending at γ, the β stream is already in the fixed
complement. Reading it at the preceding link gives the exact extension
element to absorb into the last parent. The actual flat pin array
is retained throughout.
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

variable (sys : System5) (extra : ℕ) (vk : Digest64)
  (outside : Table) (a : Sponge.Attempt)

def x₃ (r : UInt64) (G : Side sys extra r) (F : Active sys extra) :=
  third sys extra outside r G (F (.inl (x₂ sys extra vk a r G F)))

def field (v : Row 40) := OpeningDraw.read41 (toP3Digest ∘ v)

def reply (F : Active sys extra) (m : Parent sys extra) : Row 40 :=
  fun i => F (.inr (((),F (.inl m)),i))

variable {sys extra vk outside a} {b : BatchBounds} {F : Active sys extra}

section Second

variable {G : Side sys extra 2} (ok : Ready sys extra b vk outside a (world sys extra 2 G F))
include ok

theorem Ready.beta_read :
    field (reply sys extra F (x₂ sys extra vk a 2 G F)) =
      some (beta sys extra vk outside a (world sys extra 2 G F)) := by
  have draw := (LookupDraw.lookup_size (transcript sys extra 2 outside G F)
    (Profile.capped sys) vk a ok.live ok.nonempty).1
  rw [ok.second_digest,OpeningDraw.read,short] at draw
  exact draw

end Second

section Third

variable {r : UInt64} {G : Side sys extra r} (ok : Ready sys extra b vk outside a (world sys extra r G F))
variable (ne : 2 ≠ r)
include ok ne

theorem Ready.prior_beta :
    prior sys extra outside r G 2 (prev sys extra (x₃ sys extra vk outside a r G F)) =
      some (beta sys extra vk outside a (world sys extra r G F)) := by
  unfold x₃ third
  rw [put_prev]
  exact ok.beta_field ne

theorem Ready.third_key :
    parent sys extra (x₃ sys extra vk outside a r G F) =
      LookupDraw.gammaKey (transcript sys extra r outside G F) (Profile.capped sys) vk a := by
  let T := world sys extra r G F
  let x := (LookupDraw.shared (WireHash.feed sys extra outside T) (Profile.capped sys) vk a).1
  have fit : (Physical.bytes [.ext x]).size ≤ span sys extra - 72 := by
    rw [LookupDraw.ext_size]
    have h : 18037 ≤ span sys extra := WireHash.enough ..
    omega
  have read : prior sys extra outside r G 2 (F (.inl (x₂ sys extra vk a r G F))) =
      some (V7Sample.model x) := ok.beta_field ne
  simp only [x₃,third,read,Option.map_some,Equiv.symm_apply_apply,Option.getD_some]
  rw [put_parent _ _ _ fit,LookupDraw.gammaKey,ok.second_digest]
  rfl

theorem Ready.third_digest :
    transcript sys extra r outside G F
        (LookupDraw.gammaKey (transcript sys extra r outside G F) (Profile.capped sys) vk a) =
      toP3Digest (F (.inl (x₃ sys extra vk outside a r G F))) := by
  rw [←ok.third_key ne]
  exact on_image sys extra r outside G F (.inl _)

end Third

section Last

variable {G : Side sys extra 3} (ok : Ready sys extra b vk outside a (world sys extra 3 G F))
include ok

theorem Ready.gamma_read :
    field (reply sys extra F (x₃ sys extra vk outside a 3 G F)) =
      some (gamma sys extra vk outside a (world sys extra 3 G F)) := by
  have draw := (LookupDraw.lookup_size (transcript sys extra 3 outside G F)
    (Profile.capped sys) vk a ok.live ok.nonempty).2
  rw [ok.third_digest (by decide),OpeningDraw.read,short] at draw
  exact draw

end Last

end Cryptix.CertiAkita.V7.PrefixChain
