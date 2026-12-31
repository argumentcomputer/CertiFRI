import CheckV7Front
import CheckV7FixedDegree
import CryptixProofs.CertiAkita.V7Profile

/-!
# Equivalence of the single-shard v7 boundary and its priced typed verifier

The original verification, claim scope, key and proof bytes are kept
together. The extra profile conditions are explicit on the left of
the equivalence. The right side uses exactly the checked field rows
and a full decoded batch accepted by the Cryptix core. No independent
choice of a transcript or of the numerical degree is permitted.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct

open Cryptix.CertiAkita
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire
open QromBridge
open Ix.Cert.MultiStark.V7PureVerifier

variable (p : Policy) (i : Issue) (r : Root) (f : Form) (pin : Pins)
  (k : DecodedV7Key) (b : BatchBounds)

def Inside := ∃ pb, Core p i f k pb ∧ V7.Profile.within k.sys b pb = true

def Admitted :=
  Target p i r f pin k ∧
  ∃ pb, Decoder.run V7Raw.bodyDecoder (body f i.envelope) = some pb ∧
    V7.Profile.within k.sys b pb = true

def Witness (advice : ClaimWire.Advice) (pb : V7Raw.Body) :=
  Host p i r f pin ∧
  (∀ z ∈ constraints p i f pin k advice, z = 0) ∧
  Decoder.run V7Raw.bodyDecoder (body f i.envelope) = some pb ∧
  V7.Profile.verify k.sys b k.vkDigest64 (words p) pb = true

attribute [local irreducible] V7.Profile.verify V7.Profile.within
  Decoder.run V7Raw.bodyDecoder ClaimWire.honest

variable {i k} (key : decodeV7Key i.vk = some k)

include key

theorem admitted_iff :
    Admitted p i r f pin k b ↔
      Host p i r f pin ∧ p.expects i.claims = true ∧ Header p i f pin ∧
      (scope p).claim.toBytes = ClaimTrace.claimed i ∧ Inside p i f k b := by
  rw [Admitted,target_iff p r f pin key]
  constructor
  · rintro ⟨⟨host,ok,hdr,label,pb,d,core⟩,z,d',allowed⟩
    cases Option.some.inj (d.symm.trans d')
    exact ⟨host,ok,hdr,label,pb,⟨d,core⟩,allowed⟩
  · rintro ⟨host,ok,hdr,label,pb,core,allowed⟩
    exact ⟨⟨host,ok,hdr,label,pb,core⟩,pb,core.1,allowed⟩

theorem witness_iff (a : ClaimWire.Advice) (pb : V7Raw.Body) :
    Witness p i r f pin k b a pb ↔
      Admitted p i r f pin k b ∧ a = ClaimWire.honest p i ∧
      Decoder.run V7Raw.bodyDecoder (body f i.envelope) = some pb := by
  rw [Witness]
  erw [V7.Profile.verify_iff k.sys b k.vkDigest64 (words p) pb]
  constructor
  · rintro ⟨host,gates,read,paid,one,claims,verified⟩
    have left := (List.forall_mem_append.mp (show ∀ z ∈
      (ClaimWire.constraints p i a ++ envelope p i f pin k) ++ masks i f k, z = 0 from gates)).1
    have first := (List.forall_mem_append.mp left).1
    have expected := ((claim_iff p a).mp first).2.1
    have accepted := (V7Raw.eligible_iff key (decode p i expected) read).mpr
      ⟨one,(V7Raw.claims_map pb).trans claims,verified⟩
    have target := (gates_iff p r f pin a key).mp ⟨host,gates,accepted.2⟩
    exact ⟨⟨target.1,_,read,paid⟩,target.2,read⟩
  · rintro ⟨admit,same,read⟩
    obtain ⟨_,_,_,_,z,⟨d,one,cl,verification⟩,paid⟩ := (admitted_iff p r f pin b key).mp admit
    cases Option.some.inj (d.symm.trans read)
    obtain ⟨host,gates,_⟩ := (gates_iff p r f pin a key).mpr ⟨admit.1,same⟩
    exact ⟨host,gates,d,paid,one,(V7Raw.claims_map _).symm.trans cl,verification⟩

theorem unique :
    Admitted p i r f pin k b ↔
      ∃! pair : ClaimWire.Advice × V7Raw.Body, Witness p i r f pin k b pair.1 pair.2 := by
  constructor
  · intro ok
    obtain ⟨pb,read,_⟩ := ok.2
    refine ⟨(ClaimWire.honest p i,pb),(witness_iff p r f pin b key ..).mpr ⟨ok,rfl,read⟩,?_⟩
    rintro ⟨a,z⟩ h
    obtain ⟨_,same,d⟩ := (witness_iff p r f pin b key a z).mp h
    exact Prod.ext same (Option.some.inj (d.symm.trans read))
  · rintro ⟨⟨a,pb⟩,w,_⟩
    exact ((witness_iff p r f pin b key a pb).mp w).1

end Ix.Cert.Akita.Binding.Direct
