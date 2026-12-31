import Ix.Cert.Akita.Admission
import CheckV7Prefix
import CheckV7Profile

/-!
# The actual Ix Route A comparison with the numerical admission gate

The theorem is about the exact executable on both input bodies. It
combines all framing equations, the original key identifiers, the
verified single-shard batch and APQ2 acceptance. The APQ2 statement
has the original claim digest. Its table still has to represent the
full aggregation computation for proof compression.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.P3.Wire
open QromBridge
open Ix.Cert.MultiStark.V7PureVerifier

variable (p : Policy) (i : Issue) (r : Root) (f : Form) (pin : Pins)
  (k : DecodedV7Key) (b : BatchBounds)

def Outer :=
  i.packet.size < 100000 ∧ ∃ s, Fp128.setup? Fp128.seed = some s ∧
    Public.verifyFor (scope p) s p.context i.packet = true

def Accepted := Admission.verify p b i.vk i.claims i.envelope i.packet = true

theorem payload : Admission.payload? (f.route r) i.envelope = some (body f i.envelope) := by
  cases f <;> rfl

attribute [local irreducible] V7.Prefix.check V7.Profile.within decodeV7Key
  inner? statement? Fp128.setup? Public.verifyFor

theorem simultaneous (form : p.route = f.route r) :
    Accepted p i b ↔
      Outer p i ∧ ∃ pin k, decodeV7Key i.vk = some k ∧
        V7.FixedKey.check (V7.Profile.capped k.sys) b = true ∧ Admitted p i r f pin k b := by
  rw [Accepted,Admission.verify_iff,Admission.permits_iff,form,payload]
  constructor
  · rintro ⟨linked,raw,k,same,key,keyOk,check⟩
    cases Option.some.inj same
    obtain ⟨short,pin,st,s,inside,setup,yes⟩ := (linked_iff ..).mp linked
    obtain ⟨ok,scopeEq,_⟩ := (Binding.inner_iff ..).mp inside
    cases Option.some.inj (scopeEq.symm.trans (claim_statement p i ok))
    have inner : Inner p i r f pin := ⟨form,inside⟩
    have pass := ((inner_iff ..).mp inner).2.2.2
    obtain ⟨_,_,pb,_,_,decoded,_⟩ := (V7Raw.raw_iff ..).mp pass
    obtain ⟨guard,within⟩ := (V7Raw.prefix_iff key decoded pass b).mp check
    have scopeBytes := Except.ok.inj ((claim_hash p i ok).symm.trans (linked_bytes linked).1)
    exact ⟨⟨short,s,setup,yes⟩,pin,k,key,keyOk,⟨inner,scopeBytes,guard⟩,pb,decoded,within⟩
  · rintro ⟨⟨short,s,setup,yes⟩,pin,k,key,keyOk,⟨inner,_,guard⟩,pb,decoded,within⟩
    have pass := ((inner_iff ..).mp inner).2.2.2
    exact ⟨(linked_iff ..).mpr ⟨short,pin,_,s,inner.2,setup,yes⟩,_,k,rfl,key,keyOk,
      (V7Raw.prefix_iff key decoded pass b).mpr ⟨guard,within⟩⟩

theorem relation (form : p.route = f.route r) :
    Accepted p i b ↔
    Outer p i ∧ ∃ (pin : Pins) (k : DecodedV7Key), decodeV7Key i.vk = some k ∧
      V7.FixedKey.check (V7.Profile.capped k.sys) b = true ∧
      ∃! pair : ClaimWire.Advice × V7Raw.Body, Witness p i r f pin k b pair.1 pair.2 := by
  rw [simultaneous p i r f b form]
  refine and_congr_right fun _ => exists_congr fun x => exists_congr fun y => ?_
  exact and_congr_right fun key => and_congr_right fun _ => unique p r f x b key

theorem receipt (form : p.route = f.route r) (yes : Accepted p i b) :
    Outer p i ∧ ∃ (pin : Pins) (k : DecodedV7Key) (a : ClaimWire.Advice) (pb : V7Raw.Body),
      decodeV7Key i.vk = some k ∧ Host p i r f pin ∧
      V7Key.Facts i.vk k ∧ V7.FixedKey.check (V7.Profile.capped k.sys) b = true ∧
      Identity r pin p.allowed ∧
      (Address.b2m16 i.vk).hash = pin.whole.toBytes ∧
      V7Raw.bodyDecoder.run (body f i.envelope) = some pb ∧
      (constraints p i f pin k a).length = 105882 + headerCount f + 2*k.sys.circuits.size ∧
      (∀ z ∈ constraints p i f pin k a, z = 0) ∧
      V7.Profile.Receipt k.sys b k.vkDigest64 (words p) pb := by
  obtain ⟨out,pin,k,key,keyOk,⟨a,pb⟩,w,_⟩ := (relation p i r f b form).mp yes
  obtain ⟨host,fields,read,verified⟩ := w
  obtain ⟨identity,whole,_⟩ := Host.key p i r f pin host
  exact ⟨out,pin,k,a,pb,key,host,V7Key.decoded key,keyOk,identity,whole,read,count ..,
    fields,(V7.Profile.receipt_iff k.sys b).mp verified⟩

end Ix.Cert.Akita.Binding.Direct
