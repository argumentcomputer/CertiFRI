import CryptixProofs.CertiAkita.V7ChainReplay

/-!
# Reading the prefix of a stored absorption chain

The first two labels recover the complete preamble and the shaped
arrays of pinned evaluations. The previous state of the second label
points to the first squeeze stream. No prior output field is assumed
to be public or provided by the selected packet.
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

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) (a : Sponge.Attempt)

abbrev Context := Pre × DrawPins.Pins × Fp5Model

variable (r : UInt64) (G : Side sys extra r) (F : Active sys extra)

def x₁ := first sys extra vk a (G (seed sys extra r))
def x₂ := second sys extra a (F (.inl (x₁ sys extra vk a r G)))

def parse (m₁ m₂ : Parent sys extra) : Option Context := do
  let pre ← DrawLabel.readKey? (Profile.capped sys) vk (parent sys extra m₁)
  let p ← DrawPins.read? (Profile.capped sys) pre m₂.2.val.2
  let z ← prior sys extra outside r G 1 (prev sys extra m₂)
  return (pre,p,z)

def beta (T : World sys extra) :=
  (LookupDraw.shared (WireHash.feed sys extra outside T) (Profile.capped sys) vk a).1.toModel

def gamma (T : World sys extra) :=
  (LookupDraw.shared (WireHash.feed sys extra outside T) (Profile.capped sys) vk a).2.1.toModel

def data (T : World sys extra) : Context :=
  (a.batch.preamble,a.pinned,PinDraw.z sys extra outside vk a T)

variable {sys extra b vk outside a r G F}
    (ok : Ready sys extra b vk outside a (world sys extra r G F))

include ok

theorem Ready.first :
    parent sys extra (x₁ sys extra vk a r G) =
      Physical.nextKey (transcript sys extra r outside G F) (Profile.capped sys) vk a := by
  rw [x₁,PrefixChain.first,put_parent _ _ _ ok.firstFit,Physical.nextKey]
  change Key.absorb 1 _ _ = Key.absorb 1
    (transcript sys extra r outside G F (Physical.initKey (v7BatchSeedBytes 0 sys.fri))) _
  rw [initial]

theorem Ready.first_digest :
    transcript sys extra r outside G F
        (Physical.nextKey (transcript sys extra r outside G F) (Profile.capped sys) vk a) =
      toP3Digest (F (.inl (x₁ sys extra vk a r G))) := by
  rw [← ok.first]
  exact on_image sys extra r outside G F (.inl _)

theorem Ready.second :
    parent sys extra (x₂ sys extra vk a r G F) =
      LookupDraw.betaKey (transcript sys extra r outside G F) (Profile.capped sys) vk a := by
  rw [x₂,PrefixChain.second,put_parent _ _ _ ok.secondFit,LookupDraw.betaKey,ok.first_digest]
  rfl

theorem Ready.second_digest :
    transcript sys extra r outside G F
        (LookupDraw.betaKey (transcript sys extra r outside G F) (Profile.capped sys) vk a) =
      toP3Digest (F (.inl (x₂ sys extra vk a r G F))) := by
  rw [← ok.second]
  exact on_image sys extra r outside G F (.inl _)

theorem Ready.first_field (ne : 1 ≠ r) :
    prior sys extra outside r G 1 (prev sys extra (x₂ sys extra vk a r G F)) =
      some (PinDraw.z sys extra outside vk a (world sys extra r G F)) := by
  have success := PinDraw.live_of_safe (sys := sys) (a := a) vk extra ok.live
  have draw := OpeningDraw.success (transcript sys extra r outside G F)
    (Profile.capped sys) vk a success
  rw [ok.first_digest] at draw
  rw [x₂,PrefixChain.second,put_prev,prior_eq _ _ _ _ _ F ne,LookupDraw.stream_one]
  exact draw

theorem Ready.parse (ne : 1 ≠ r) (fixed : FixedKey.check (Profile.capped sys) b = true) :
    PrefixChain.parse sys extra vk outside r G
      (x₁ sys extra vk a r G) (x₂ sys extra vk a r G F) =
      some (data sys extra vk outside a (world sys extra r G F)) := by
  have pending : (x₂ sys extra vk a r G F).2.val.2 = DrawPins.pending a.pinned := by
    rw [x₂,PrefixChain.second,put,dite_eq_left ok.secondFit]
  unfold PrefixChain.parse
  rw [ok.first,ok.valid.parse vk fixed,pending,ok.first_field ne]
  simp only [bind,Option.bind_some,ok.recover]
  rfl

theorem Ready.beta_field (ne : 2 ≠ r) :
    prior sys extra outside r G 2 (F (.inl (x₂ sys extra vk a r G F))) =
      some (beta sys extra vk outside a (world sys extra r G F)) := by
  have draw := (LookupDraw.lookup_size (transcript sys extra r outside G F)
    (Profile.capped sys) vk a ok.live ok.nonempty).1
  rw [ok.second_digest] at draw
  rw [prior_eq _ _ _ _ _ F ne]
  exact draw

end Cryptix.CertiAkita.V7.PrefixChain
