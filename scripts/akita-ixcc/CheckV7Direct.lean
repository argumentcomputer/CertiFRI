import CheckV7ActivityGates
import CheckBindingWire
import CheckV7Key

/-!
# Route A verification on the original key and claim bytes

The caller selects the raw batch or the transparent v7 envelope. A
successful Ix check determines the statement from the serialized
policy row. The proof carries the complete key address, embedded
digest and authenticated program digest separately. The core verifier
uses the embedded digest as the initial transcript input.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiWHIR
open QromBridge (Issue)
open Ix.Cert.MultiStark.V7PureVerifier

inductive Form where
  | raw
  | transparent
  deriving DecidableEq

def Form.route (r : Root) : Form → Route
  | .raw => .raw r
  | .transparent => .transparent r

def body : Form → ByteArray → ByteArray
  | .raw => id
  | .transparent => V7Envelope.body

def words (p : Policy) := #[QromBridge.ClaimHash.row p]

def scope (p : Policy) : Paired.Public.Statement :=
  ⟨ofP3Digest (Hop3Air.v7ClaimDigest64 (words p)),p.cm⟩

variable (p : Policy) (i : Issue) (r : Root) (f : Form) (pin : Pins)

theorem claim_hash (h : p.expects i.claims = true) :
    v7ClaimDigest64OfBytes i.claims = .ok (scope p).claim.toBytes := by
  rw [((expects_iff ..).mp h).2.2,v7ClaimDigest64OfBytes,QromBridge.ClaimHash.decode_policy]
  rfl

theorem claim_statement (h : p.expects i.claims = true) :
    statement? i.claims p.cm = some (scope p) :=
  (statement_iff ..).mpr ⟨claim_hash p i h,rfl⟩

def Host :=
  p.route = f.route r ∧ KeyBinding r pin i.vk ∧ allowed? r pin = some p.allowed

def Header : Prop :=
  match f with
  | .raw => True
  | .transparent =>
    V7Envelope.Authorized pin (scope p).claim i.vk i.claims i.envelope

def Inner := p.route = f.route r ∧
  inner? p i.vk i.claims i.envelope = some (pin,scope p)

attribute [local irreducible] inner? Policy.expects statement? allowed? checkKey pins?
  verifyProtocolV7Bytes scope

theorem route_iff :
    (f.route r).check pin (scope p).claim i.vk i.claims i.envelope = true ↔
    Header p i f pin ∧ verifyProtocolV7Bytes i.vk i.claims (body f i.envelope) = true := by
  cases f with
  | raw => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | transparent => exact V7Envelope.transparent_iff ..

theorem inner_iff : Inner p i r f pin ↔
    Host p i r f pin ∧ p.expects i.claims = true ∧ Header p i f pin ∧
    verifyProtocolV7Bytes i.vk i.claims (body f i.envelope) = true := by
  have root : (f.route r).root = r := by cases f <;> rfl
  rw [Inner,Binding.inner_iff]
  constructor
  · rintro ⟨form,correct,_,pins,allowed,key,accepted⟩
    rw [form,root] at pins allowed key
    rw [form,route_iff] at accepted
    exact ⟨⟨form,key_binding pins key,allowed⟩,correct,accepted⟩
  · rintro ⟨⟨form,key,allowed⟩,correct,h⟩
    rw [form,root]
    exact ⟨rfl,correct,claim_statement p i correct,key.1,allowed,key.2.1,(route_iff ..).mpr h⟩

theorem verify_iff :
    (p.route = f.route r ∧ verifyInner p i.vk i.claims i.envelope = true) ↔
    ∃ pin, Inner p i r f pin := by
  rw [verifyInner,Option.isSome_iff_exists]
  constructor
  · rintro ⟨form,⟨pin,st⟩,ok⟩
    obtain ⟨expects,read,_⟩ := (Binding.inner_iff ..).mp ok
    cases Option.some.inj (read.symm.trans (claim_statement p i expects))
    exact ⟨pin,form,ok⟩
  · rintro ⟨pin,form,ok⟩
    exact ⟨form,_,ok⟩

theorem Host.key (host : Host p i r f pin) :
    Identity r pin p.allowed ∧ (Address.b2m16 i.vk).hash = pin.whole.toBytes ∧
    ∃ (k : DecodedV7Key) (m : Hop3Air.V7VkDigestMeta), decodeV7Key i.vk = some k ∧ V7Key.Facts i.vk k ∧
      m.lookupPrefixLens.size = k.sys.circuits.size ∧ m.userMaxes.size = k.sys.circuits.size ∧
      Hop3Air.v7VkDigest64 k.sys m = k.vkDigest64 ∧
      k.vkDigest64 = toP3Digest pin.embedded ∧
      Hop3Air.v7VkAuthDigest64 k.sys m = toP3Digest r.program.vkDigest64 :=
  ⟨identity_of_allowed host.2.2,V7Key.bound_key host.2.1⟩

end Ix.Cert.Akita.Binding.Direct
