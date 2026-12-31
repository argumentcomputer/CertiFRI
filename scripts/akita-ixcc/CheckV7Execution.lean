import CheckV7Admission
import CryptixProofs.CertiAkita.V7DuplexBatch
import CryptixProofs.CertiAkita.V7Tagged

/-!
# The Ix comparison and the two checks inside its probability experiment

All public inputs, decoded original bytes, gates, schedule and charges
are shared. The two variable pieces are the typed pinned batch test and
the APQ2 transcript. Substituting the deployed batch challenger and the
concrete APQ2 hash recovers Ix acceptance on all bytes. The uniform
experiment substitutes the finite sponge verifier and the tagged APQ2
oracle. Identifying the two transcript protocols is a separate obligation.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.Merkle.Blake2b8Way
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)

variable (p : Policy) (i : Issue) (r : Root) (f : Form)
  (k : DecodedV7Key) (b : BatchBounds) (s : FirstFold.Setup)

def allow (st : Public.Statement) := decide (st = scope p)

def keep (pb : V7Raw.Body) :=
  V7.Profile.within k.sys b pb = true ∧ pb.batch.preamble.headers.size = 1 ∧
  v7BatchClaims pb = words p ∧ Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
  v7PowWitnessesCanonical k.sys.fri pb = true

def native (pb : V7Raw.Body) :=
  verifyBatchPinned true v7InputMmcs v7FriMmcs v7BatchChallenger
    (V7Duplex.start (V7.Profile.capped k.sys) k.vkDigest64)
    (V7.Profile.capped k.sys) pb = true

def resolves (inner : V7Raw.Body → Prop) (H : Public.Hash) :=
  i.packet.size < 100000 ∧ decodeV7Key i.vk = some k ∧
  V7.FixedKey.check (V7.Profile.capped k.sys) b = true ∧
  (Public.real (allow p) s p.context i.packet).run H = true ∧
  ∃ (pin : Pins) (a : QromBridge.ClaimWire.Advice) (pb : V7Raw.Body),
    Host p i r f pin ∧ (∀ z ∈ constraints p i f pin k a, z = 0) ∧
    Decoder.run V7Raw.bodyDecoder (body f i.envelope) = some pb ∧
    keep p k b pb ∧ inner pb

attribute [local irreducible] verifyBatchPinned v7BatchClaims v7BatchInit
  Public.verifyAuthorized Fp128.setup?

theorem core_iff (pb : V7Raw.Body) (ready : V7.Profile.within k.sys b pb = true)
    (one : pb.batch.preamble.headers.size = 1) (same : v7BatchClaims pb = words p) :
    verifyBatchV7Core k.sys k.vkDigest64 (v7ClaimDigest64 (words p)) pb = true ↔
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      v7PowWitnessesCanonical k.sys.fri pb = true ∧ native k pb := by
  have price := (V7.Profile.prepared_iff k.sys b).mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).1
  have h := V7Degree.core_iff k.sys k.vkDigest64 (v7ClaimDigest64 (words p)) pb _ price.2.1
  have degree := of_decide_eq_true (Bool.and_eq_true_iff.mp ready).2
  rw [and_iff_left degree] at h
  rw [←h]
  have floor := (V7.Schedule.admits_iff _).mpr price.1
  have multi := decide_eq_true price.1.multi
  unfold verifyBatchV7Core
  dsimp only
  change (meetsCdhz25FloorHop3 0 k.sys.fri &&
    decide (0 < pb.batch.preamble.headers.size && pb.batch.preamble.headers.size ≤ hop3MaxShards) &&
    Admissible.fixedActiveOk k.sys pb.batch.preamble &&
    (v7ClaimDigest64 (v7BatchClaims pb) == v7ClaimDigest64 (words p)) &&
    v7PowWitnessesCanonical k.sys.fri pb &&
    verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
      v7BatchChallenger (V7Duplex.start (V7.Profile.capped k.sys) k.vkDigest64)
      (V7.Profile.capped k.sys) pb) = true ↔ _
  rw [one,floor,multi,same,beq_self_eq_true]
  rw [show decide (0 < 1 && 1 ≤ hop3MaxShards) = true by decide]
  simp only [Bool.true_and,Bool.and_true,Bool.and_eq_true,and_assoc,native]

theorem batch_iff (pb : V7Raw.Body) :
    V7.Profile.verify k.sys b k.vkDigest64 (words p) pb = true ↔
      keep p k b pb ∧ native k pb := by
  have h := V7.Profile.verify_iff k.sys b k.vkDigest64 (words p) pb
  refine h.trans ?_
  rw [keep,and_assoc,and_assoc,and_assoc]
  exact and_congr_right fun ready => and_congr_right fun one =>
    and_congr_right fun same => (core_iff p k b pb ready one same).trans and_assoc.symm

theorem deployed (form : p.route = f.route r)
    (key : decodeV7Key i.vk = some k) (setup : Fp128.setup? Fp128.seed = some s) :
    Admission.verify p b i.vk i.claims i.envelope i.packet = true ↔
      resolves p i r f k b s (native k) Family.concrete := by
  change Accepted p i b ↔ _
  rw [resolves,Public.real_concrete]
  constructor
  · intro yes
    obtain ⟨⟨short,s',setup',outer⟩,pin,k',a,pb,read,host,_,fixed,_,_,bodyRead,_,gates,paid⟩ :=
      receipt p i r f b form yes
    cases Option.some.inj (key.symm.trans read)
    cases Option.some.inj (setup.symm.trans setup')
    exact ⟨short,key,fixed,outer,pin,a,pb,host,gates,bodyRead,
      (batch_iff ..).mp ((V7.Profile.receipt_iff ..).mpr paid)⟩
  · rintro ⟨short,_,fixed,outer,pin,a,pb,host,gates,read,kept,yes⟩
    have ok : Witness p i r f pin k b a pb :=
      ⟨host,gates,read,(batch_iff ..).mpr ⟨kept,yes⟩⟩
    exact (simultaneous p i r f b form).mpr
      ⟨⟨short,s,setup,outer⟩,pin,k,key,fixed,((witness_iff p r f pin b key a pb).mp ok).1⟩

/-- Every accepted route determines its input format and decoded
key. Malformed keys and blinded routes have no accepting branch. -/
theorem executed :
    Admission.verify p b i.vk i.claims i.envelope i.packet = true ↔
      ∃ (r : Root) (f : Form) (k : DecodedV7Key) (s : FirstFold.Setup),
        p.route = f.route r ∧ Fp128.setup? Fp128.seed = some s ∧
        resolves p i r f k b s (native k) Family.concrete := by
  constructor
  · intro yes
    obtain ⟨linked,valid⟩ := (Admission.verify_iff ..).mp yes
    obtain ⟨_,_,_,s,_,setup,_⟩ := (linked_iff ..).mp linked
    obtain ⟨raw,k,fmt,key,_⟩ := (Admission.permits_iff ..).mp valid
    have format : ∃ r f, p.route = Form.route r f := by
      cases route : p.route with
      | raw z => exact ⟨z,.raw,rfl⟩
      | transparent z => exact ⟨z,.transparent,rfl⟩
      | _ => rw [route] at fmt; cases fmt
    obtain ⟨root,f,route⟩ := format
    exact ⟨root,f,k,s,route,setup,(deployed p i root f k b s route key setup).mp yes⟩
  · rintro ⟨root,f,k,s,route,setup,solved⟩
    exact (deployed p i root f k b s route solved.2.1 setup).mpr solved

end Ix.Cert.Akita.Binding.Direct
