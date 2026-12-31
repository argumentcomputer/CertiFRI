import CheckV7Direct

/-!
# Connecting the claim, transparent header and activity gates

This is one fp128 residual list evaluated on the original input bytes.
For an authorized decoded key and either caller-selected format, the
equations plus a successful raw batch verification are equivalent to
the Ix inner verification, the supplied claim digest, and the explicit
one-shard and fixed-activity checks. The typed batch relation below
retains the entire proof body and all its decoded claims.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct

open Cryptix.CertiAkita
open Cryptix.CertiAkita.Fp128 (F)
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiWHIR.Hop3Air (verifyBatchV7Core)
open Ix.Cert.MultiStark.V7PureVerifier
open QromBridge (Issue)
open QromBridge
open V7Envelope.HeaderGates (input)

variable (p : Policy) (i : Issue) (r : Root) (f : Form) (pin : Pins)
  (k : DecodedV7Key) (w : ClaimWire.Advice)

def envelope : List F :=
  match f with
  | .raw => []
  | .transparent =>
    V7Envelope.HeaderGates.withPins pin (scope p).claim (input k (words p) i.envelope)

def masks := V7Raw.ActivityGates.gates
  (V7Raw.ActivityGates.input k (body f i.envelope))

def constraints : List F :=
  ClaimWire.constraints p i w ++ envelope p i f pin k ++ masks i f k

def headerCount : Form → Nat
  | .raw => 0
  | .transparent => 269

theorem count :
    (constraints p i f pin k w).length =
      105882 + headerCount f + 2 * k.sys.circuits.size := by
  rw [constraints,List.length_append,List.length_append,ClaimWire.count,
    masks,V7Raw.ActivityGates.count]
  cases f <;> simp only [envelope,headerCount,List.length_nil,V7Envelope.HeaderGates.pinned_count]
    <;> omega

def Target := Inner p i r f pin ∧
  (scope p).claim.toBytes = ClaimTrace.claimed i ∧
  V7Guard.eligible k.sys (body f i.envelope) = true

def Core (pb : V7Raw.Body) :=
  Decoder.run V7Raw.bodyDecoder (body f i.envelope) = some pb ∧
  pb.batch.preamble.headers.size = 1 ∧ V7Raw.orderedClaims pb = words p ∧
  verifyBatchV7Core k.sys k.vkDigest64 (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 (words p))
    pb = true

attribute [local irreducible] ClaimWire.honest ClaimWire.constraints scope words
  verifyProtocolV7Bytes v7ClaimDigest64OfBytes V7Guard.eligible
  V7Envelope.HeaderGates.withPins V7Raw.ActivityGates.input

theorem decode (ok : p.expects i.claims = true) : decodeClaims i.claims = some (words p) := by
  rw [((expects_iff ..).mp ok).2.2]
  unfold words
  exact ClaimHash.decode_policy p

variable {i k}

theorem claim_iff :
    (∀ z ∈ ClaimWire.constraints p i w, z = 0) ↔
      w = ClaimWire.honest p i ∧ p.expects i.claims = true ∧
      (scope p).claim.toBytes = ClaimTrace.claimed i := by
  rw [←ClaimTrace.zero_iff,← ClaimWire.check,ClaimWire.faithful]
  refine and_congr_right fun _ => and_congr_right fun ok => ?_
  rw [claim_hash p i ok,Except.ok.injEq]

theorem envelope_iff (key : decodeV7Key i.vk = some k) (ok : p.expects i.claims = true) :
    (∀ z ∈ envelope p i f pin k, z = 0) ↔ Header p i f pin := by
  cases f with
  | raw => simp [envelope,Header]
  | transparent =>
    exact V7Envelope.HeaderGates.authorized_iff key (decode p i ok) pin (scope p).claim i.envelope

def Raw (i : Issue) (f : Form) :=
  verifyProtocolV7Bytes i.vk i.claims (body f i.envelope) = true

theorem gates_iff (key : decodeV7Key i.vk = some k) :
    (Host p i r f pin ∧ (∀ z ∈ constraints p i f pin k w, z = 0) ∧ Raw i f) ↔
      Target p i r f pin k ∧ w = ClaimWire.honest p i := by
  rw [constraints,List.forall_mem_append,List.forall_mem_append,claim_iff,Target,inner_iff]
  constructor
  · rintro ⟨host,⟨⟨⟨same,ok,claim⟩,hdr⟩,activity⟩,raw⟩
    obtain ⟨_,_,_,_,_,read,_⟩ := (V7Raw.raw_iff ..).mp raw
    exact ⟨⟨⟨host,ok,(envelope_iff p f pin key ok).mp hdr,raw⟩,claim,
      (V7Raw.ActivityGates.eligible_iff key read).mp activity⟩,same⟩
  · rintro ⟨⟨⟨host,ok,hdr,raw⟩,claim,activity⟩,same⟩
    obtain ⟨_,_,_,_,_,read,_⟩ := (V7Raw.raw_iff ..).mp raw
    exact ⟨host,⟨⟨⟨same,ok,claim⟩,(envelope_iff p f pin key ok).mpr hdr⟩,
      (V7Raw.ActivityGates.eligible_iff key read).mpr activity⟩,raw⟩

theorem target_iff (key : decodeV7Key i.vk = some k) :
    Target p i r f pin k ↔
      Host p i r f pin ∧ p.expects i.claims = true ∧ Header p i f pin ∧
      (scope p).claim.toBytes = ClaimTrace.claimed i ∧ ∃ pb, Core p i f k pb := by
  rw [Target,inner_iff]
  constructor
  · rintro ⟨⟨host,ok,hdr,raw⟩,claim,guard⟩
    obtain ⟨_,_,pb,_,_,read,_⟩ := (V7Raw.raw_iff ..).mp raw
    exact ⟨host,ok,hdr,claim,pb,read,
      (V7Raw.eligible_iff key (decode p i ok) read).mp ⟨guard,raw⟩⟩
  · rintro ⟨host,ok,hdr,claim,pb,read,core⟩
    obtain ⟨guard,raw⟩ := (V7Raw.eligible_iff key (decode p i ok) read).mpr core
    exact ⟨⟨host,ok,hdr,raw⟩,claim,guard⟩

end Ix.Cert.Akita.Binding.Direct
