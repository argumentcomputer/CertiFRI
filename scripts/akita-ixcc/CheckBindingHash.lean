import CheckBinding
import CryptixProofs.CertiAkita.OuterHash
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import Cryptix.CertiBlake2b.P3Bridge

/-!
# Replaying the original v7 claim digest from a linked APQ2 issue

The canonical batch contains one row with 18 Goldilocks words. V7
hashes the 144 field bytes without either bincode length. The replay
uses exactly the verifier's personalization and the full digest at
packet offsets 4 through 67. A narrow WHIR route still uses this
original batch for the APQ2 claim.

This checks the local BLAKE2b trace only. It does not encode the
remaining Ix verifier as a trace or hide the inner proof.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimHash

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiBlake2b
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64 v7ClaimDigest64OfBytes)

abbrev Words := Array (Array Goldilocks)

def canonical (x : Aiur.G) : Goldilocks := ⟨x.val,x.property⟩

def row (p : Policy) :=
  (Aiur.buildClaim 0 (Aggr.pubInput p.allowed p.outClaimBytes) #[]).map canonical

theorem row_size (p : Policy) : (row p).size = 18 := by
  simp [row,Aiur.buildClaim,Aggr.pubInput,_root_.MultiStark.digestGs]

/-- Bincode and the CLI word emitter use the same byte order. -/
private theorem little (k n : ℕ) :
    Cryptix.CertiFRI.P3.Wire.encLE k n =
      (List.range k).map fun i => UInt8.ofNat (n >>> (8*i) % 256) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Cryptix.CertiFRI.P3.Wire.encLE,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        show 2 ^ (8*i.succ) = 256 * 2^(8*i) by rw [Nat.mul_succ,Nat.pow_add];ring]

open Cryptix.CertiFRI.P3.Wire in
private theorem single_row (r : Array Aiur.G) :
    _root_.MultiStark.serializeClaims #[r] = encodeClaims #[r.map canonical] := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [_root_.MultiStark.serializeClaims,encodeClaims,encClaims,encVec,encMany,encU64,encFelt,
    little,_root_.MultiStark.u64le,List.flatMap,Array.toList_flatten,Function.comp_def,
    List.map_map,Array.toList_map,canonical]

theorem stored (p : Policy) :
    p.claimsBytes = Cryptix.CertiFRI.P3.Wire.encodeClaims #[row p] := by
  rw [claims_encoding,single_row]
  rfl

theorem decode_policy (p : Policy) :
    Cryptix.CertiFRI.P3.Wire.decodeClaims p.claimsBytes = some #[row p] := by
  rw [stored]
  apply Cryptix.CertiFRI.P3.Wire.decodeClaims_encodeClaims
  simp [Cryptix.CertiFRI.P3.Wire.ClaimsWireOk,row_size]

def flatten (cs : Words) : ByteArray :=
  cs.foldl (fun b r => r.foldl Goldilocks.pushBytes b) ByteArray.empty

def message (p : Policy) := flatten #[row p]

private theorem field_size (b : ByteArray) (x : Goldilocks) :
    (Goldilocks.pushBytes b x).size = b.size + 8 := by
  simp [Goldilocks.pushBytes]

private theorem flat_size (r : List Goldilocks) (b : ByteArray) :
    (r.foldl Goldilocks.pushBytes b).size = b.size + r.length * 8 := by
  induction r generalizing b with
  | nil => simp
  | cons a r ih =>
    rw [List.foldl_cons,ih,field_size,List.length_cons]
    omega

theorem message_size (p : Policy) : (message p).size = 144 := by
  change ((row p).foldl Goldilocks.pushBytes ByteArray.empty).size = 144
  rw [←Array.foldl_toList,flat_size,Array.length_toList,row_size]
  rfl

open Cryptix.CertiFRI.P3.Wire in
private theorem encoded_size (r : Array Goldilocks) :
    (encodeClaims #[r]).size = 16 + r.size * 8 := by
  have len (n : ℕ) : (encU64 n).length = 8 := by simp [encU64,little]
  change (encClaims #[r]).toArray.size = _
  simp [encClaims,encMany,encVec,encFelt,len,List.length_flatMap]
  omega

theorem stored_size (p : Policy) : p.claimsBytes.size = 160 := by
  rw [stored,encoded_size,row_size]

/-- P3 uses the unsalted 512-bit initial state for the v7 verifying
key domain, including the zero padding of its personalization. -/
def initial : Digest64 :=
  initState512 ByteArray.empty Blake2bDomain.v7VerifyingKey.personalBytes

theorem domain :
    Blake2bDomain.v7VerifyingKey.personalBytes = "ix/v7/vk/digest".toUTF8 ∧
    P3Bridge.toP3Digest initial = Blake2bDomain.v7VerifyingKey.initState :=
  ⟨rfl,P3Bridge.initState512_eq _⟩

theorem digest_bytes (cs : Words) :
    v7ClaimDigest64 cs = (hashWithInit initial (flatten cs)).toBytes := by
  rw [← P3Bridge.toBytes_toP3Digest,P3Bridge.hashWithInit_eq,domain.2]
  rfl

theorem digest_policy (p : Policy) :
    v7ClaimDigest64OfBytes p.claimsBytes = .ok (hashWithInit initial (message p)).toBytes := by
  rw [v7ClaimDigest64OfBytes,decode_policy]
  exact congrArg Except.ok (digest_bytes _)

abbrev Segments := List OuterBlake.Hash.Segment

def replay (p : Policy) (i : Issue) (ts : Segments) : Bool :=
  p.expects i.claims &&
    (Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims).any fun cs =>
      (Digest64.ofBytes? (i.packet.extract 4 68)).any fun out =>
        OuterBlake.Hash.check initial (flatten cs) ts out

def trace (p : Policy) := OuterBlake.Hash.trace initial (message p)

attribute [local irreducible] Digest64.toBytes hashWithInit OuterBlake.Hash.trace
  OuterBlake.Hash.check v7ClaimDigest64OfBytes

theorem replay_iff (p : Policy) (i : Issue) (ts : Segments) :
    replay p i ts = true ↔
      p.expects i.claims = true ∧ ts = trace p ∧
      v7ClaimDigest64OfBytes i.claims = .ok (i.packet.extract 4 68) := by
  rw [replay,Bool.and_eq_true]
  apply and_congr_right
  intro ok
  rw [((expects_iff ..).mp ok).2.2,decode_policy,Option.any_some,Option.any_eq_true,digest_policy]
  simp only [Digest64.ofBytes?_some_iff,OuterBlake.Hash.check_iff,Except.ok.injEq]
  constructor
  · rintro ⟨out,bytes,eq,rfl⟩
    exact ⟨eq,bytes.symm⟩
  · rintro ⟨eq,bytes⟩
    exact ⟨_,bytes.symm,eq,rfl⟩

open OuterBlake

def rounds (ts : Segments) := ts.flatMap (fun t => t.rows)

def four (t : Compression.Four) : List Row := [t.r0,t.r1,t.r2,t.r3]

def mixers (rs : List Compression.Round) :=
  rs.flatMap (fun r => four r.columns ++ four r.diagonals)

private theorem mixers_length (rs : List Compression.Round) :
    (mixers rs).length = rs.length * 8 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [mixers,List.flatMap_cons,List.length_append]
    change 8 + (mixers rs).length = _
    rw [ih,List.length_cons]
    omega

theorem geometry (p : Policy) :
    p.claimsBytes.size = 160 ∧ (message p).size = 144 ∧
    Hash.count (message p) = 1 ∧ (Hash.blocks (message p)).delta = 16 ∧
    (trace p).length = 2 ∧ (rounds (trace p)).length = 24 ∧
    (mixers (rounds (trace p))).length = 192 := by
  have n : Hash.count (message p) = 1 := by rw [Hash.count,message_size]
  have two : (trace p).length = 2 := by
    rw [trace,Hash.trace,Hash.Blocks.segment_count,n]
  have full : (rounds (trace p)).length = 24 := by
    simp only [trace,Hash.trace,n,Hash.Blocks.emit]
    simp only [rounds,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
      Compression.trace,Compression.length]
  exact ⟨stored_size p,message_size p,n,by simp only [Hash.blocks,n,message_size];rfl,
    two,full,by rw [mixers_length,full]⟩

/-- Only the local G-mixing gates are counted here. This excludes
field decoding, padding, counter construction and all other checks. -/
theorem mixing_gate_count (p : Policy) (input : Row → Fin 6 → Word) :
    ((mixers (rounds (trace p))).map (fun r =>
      (r.gates (input r 0) (input r 1) (input r 2) (input r 3)
        (input r 4) (input r 5)).length)).sum = 100608 := by
  simp only [Row.shape,List.map_const',List.sum_replicate,(geometry p).2.2.2.2.2.2]
  rfl

variable {p : Policy} {i : Issue}

theorem source_mismatch (different : i.claims ≠ p.claimsBytes) (ts : Segments) :
    replay p i ts = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact different ((expects_iff ..).mp ((replay_iff ..).mp ok).1).2.2

theorem trace_mismatch {ts : Segments} (different : ts ≠ trace p) :
    replay p i ts = false :=
  Bool.eq_false_iff.mpr fun ok => different ((replay_iff ..).mp ok).2.1

theorem digest_mismatch (p : Policy)
    (different : v7ClaimDigest64OfBytes i.claims ≠ .ok (i.packet.extract 4 68))
    (ts : Segments) : replay p i ts = false :=
  Bool.eq_false_iff.mpr fun ok => different ((replay_iff ..).mp ok).2.2

theorem wrong_shape {ts : Segments}
    (bad : ts.length ≠ 2 ∨ (rounds ts).length ≠ 24 ∨ (mixers (rounds ts)).length ≠ 192) :
    replay p i ts = false := by
  apply trace_mismatch
  rintro rfl
  obtain ⟨_,_,_,_,a,b,c⟩ := geometry p
  exact bad.elim (fun h => h a) fun rest => rest.elim (fun h => h b) (fun h => h c)

def Receipt (p : Policy) (i : Issue) : Prop :=
  p.expects i.claims = true ∧ i.claims.size = 160 ∧
  Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims = some #[row p] ∧
  v7ClaimDigest64OfBytes i.claims = .ok (i.packet.extract 4 68) ∧
  (∀ ts, replay p i ts = true ↔ ts = trace p) ∧
  ∃ d, Digest64.ofBytes? (i.packet.extract 4 68) = some d ∧
    d.toBytes = i.packet.extract 4 68 ∧
    Hash.check initial (flatten #[row p]) (trace p) d = true ∧
    (trace p).length = 2 ∧ (rounds (trace p)).length = 24 ∧
    (mixers (rounds (trace p))).length = 192

private theorem receipt
    (expected : p.expects i.claims = true)
    (digest : v7ClaimDigest64OfBytes i.claims = .ok (i.packet.extract 4 68)) :
    Receipt p i := by
  obtain ⟨_,size,source⟩ := (expects_iff ..).mp expected
  have output : (hashWithInit initial (message p)).toBytes = i.packet.extract 4 68 := by
    rw [source,digest_policy] at digest
    exact Except.ok.inj digest
  refine ⟨expected,size,source.symm ▸ decode_policy p,digest,fun ts => ?_,
    hashWithInit initial (message p),(Digest64.ofBytes?_some_iff ..).mpr output.symm,
    output,(Hash.check_iff ..).mpr ⟨rfl,rfl⟩,(geometry p).2.2.2.2⟩
  rw [replay_iff,and_iff_right expected,and_iff_left digest]

/-- The checker uses the original claim and key identity carried by
the executable linked-verification theorem. -/
theorem linked (yes : verifyLinked p i.vk i.claims i.envelope i.packet = true) : Receipt p i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,digest,_⟩ := linked_identity yes
  obtain ⟨_,_,_,read,_⟩ := linked_accepts yes
  exact receipt ((inner_iff ..).mp read).1 digest

theorem concrete (yes : (program p i).run Paired.Family.concrete = true) : Receipt p i :=
  linked ((executable p i).symm.trans yes)

/-- Changing only the APQ2 random oracle does not change which
deterministic v7 claim-hash trace the successful packet must carry. -/
theorem oracle {s : FirstFold.Setup} (setup : Fp128.setup? Fp128.seed = some s)
    {H : Paired.Public.Hash} (yes : (program p i).run H = true) : Receipt p i := by
  obtain ⟨source,len,size,_,_,hash,_⟩ := binds p i setup yes
  exact receipt ((expects_iff ..).mpr ⟨len,size,source⟩) hash

#print axioms stored
#print axioms decode_policy
#print axioms domain
#print axioms digest_policy
#print axioms replay_iff
#print axioms geometry
#print axioms mixing_gate_count
#print axioms source_mismatch
#print axioms trace_mismatch
#print axioms digest_mismatch
#print axioms wrong_shape
#print axioms linked
#print axioms concrete
#print axioms oracle

end Ix.Cert.Akita.Binding.QromBridge.ClaimHash

namespace Ix.Cert.Akita.Binding.QromBridge.ClaimHash

open Cryptix.CertiAkita.OuterAir

/-- Replay the fixed-C test vector's local claim hash. The issue has
no inner proof and is intentionally unsuitable for linked acceptance. -/
def exampleReplay (packet : ByteArray) : IO Unit := do
  let some pins := pins? .fixedC | throw (IO.userError "missing fixed-C pin")
  let some allowed := allowed? .fixedC pins | throw (IO.userError "missing fixed-C identity")
  let p : Policy := ⟨.transparent .fixedC,allowed,"APQ2 binding example".toUTF8,
    Example.commitment,fun d => { Example.context with anchor := d }⟩
  let i : Issue := ⟨.empty,p.claimsBytes,.empty,packet⟩
  let ts := trace p
  unless packet.size == 97539 && p.claimsBytes.size == 160 && (message p).size == 144 &&
      ts.length == 2 && (rounds ts).length == 24 && (mixers (rounds ts)).length == 192 &&
      replay p i ts do
    throw (IO.userError "v7 claim hash did not match the APQ2 test packet")
  let [a,b] := ts | throw (IO.userError "wrong number of BLAKE2b segments")
  let changed := { a.digest with w0 := a.digest.w0 ^^^ 1 }
  if replay p i [a] || replay p i [a,b,b] ||
      replay p i [{a with digest := changed},b] ||
      replay p i [a,{b with rows := b.rows.drop 1}] then
    throw (IO.userError "invalid compression trace accepted")
  for j in [4,67] do
    if replay p {i with packet := packet.set! j (packet[j]! ^^^ 1)} ts then
      throw (IO.userError "changed APQ2 claim byte accepted")
  if replay p {i with claims := i.claims.push 0} ts ||
      replay p {i with claims := packet.extract 4 68} ts then
    throw (IO.userError "incorrect aggregation batch accepted")
  IO.println "Checked v7 claim digest only (144 bytes, 2 compressions, 24 rounds, 192 mixing rows)."

end Ix.Cert.Akita.Binding.QromBridge.ClaimHash

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the fixed-C APQ2 fixture path")
  Ix.Cert.Akita.Binding.QromBridge.ClaimHash.exampleReplay (← IO.FS.readBinFile path)
