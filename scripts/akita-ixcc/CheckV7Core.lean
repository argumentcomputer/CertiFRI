import CheckV7One
import CheckV7KeyDecoded
import Cryptix.CertiAkita.V7Transport
import CryptixProofs.CertiAkita.V7Guard

/-!
# The executed transparent byte verifier and the Cryptix v7 core

The equality transports the actual Ix challenger through the pinned
batch verifier, on every body, including rejecting bodies. The one-shard
and fixed-activity guards are additional. They are tested on the
original bytes. Exact equality with the external claim row is retained
separately from the equality of its digest.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiAkita Cryptix.CertiFRI Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiWHIR.Hop3Air Cryptix.Merkle.Blake2b8Way
open Ix.Cert.MultiStark.V7PureVerifier
open private pinnedBatch64With prunedPaths64Dec shardHeader64Dec
  from Ix.Cert.MultiStark.V7PureVerifier

theorem transport : V7Transport.Map challenger v7BatchChallenger lift :=
  ⟨observe_map,ext_map,bits_map,ok_map⟩

variable {k : DecodedV7Key} {vk raw claims : ByteArray}
  {pb : Body} {expected : Array (Array Goldilocks)} {h : Header}
  {shard : Shard} {pins : PinRows}

theorem pinned_eq (key : decodeV7Key vk = some k) (batch : Body) :
    verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
      v7BatchChallenger (v7BatchInit (v7BatchSeedBytes 0 k.sys.fri) k.vkDigest64)
      k.sys batch = typed k batch := by
  rw [← (V7Key.decoded key).seed,initial_map]
  exact transport.batch v7InputMmcs v7FriMmcs _ k.sys _ batch

attribute [local irreducible] Wire.bool vec many V7Guard.count V7Guard.mask
  verifyBatchPinned Admissible.fixedActiveOk

theorem headers (body : Decoder.run bodyDecoder raw = some pb) :
    ∃ tail, vec shardHeader64Dec raw.data.toList = some (pb.batch.preamble.headers,tail) := by
  have read := V7Guard.full body
  unfold bodyDecoder pinnedBatch64With at read
  obtain ⟨hs,tail,start,read⟩ := bind_eq_some_inv read
  obtain ⟨msgs,_,_,read⟩ := bind_eq_some_inv read
  obtain ⟨shards,_,_,read⟩ := bind_eq_some_inv read
  obtain ⟨ps,_,_,read⟩ := bind_eq_some_inv read
  cases read
  exact ⟨_,start⟩

theorem one_iff (body : Decoder.run bodyDecoder raw = some pb) :
    V7Guard.count raw = true ↔ pb.batch.preamble.headers.size = 1 := by
  obtain ⟨_,read⟩ := headers body
  exact V7Guard.count_iff read

theorem activity (body : Decoder.run bodyDecoder raw = some pb)
    (one : pb.batch.preamble.headers = #[h]) : V7Guard.Layout raw h.active := by
  obtain ⟨_,read⟩ := headers body
  rw [one] at read
  obtain ⟨rest,first,read⟩ := V7Guard.first read
  unfold shardHeader64Dec at read
  obtain ⟨active,_,bits,read⟩ := bind_eq_some_inv read
  obtain ⟨_,_,_,read⟩ := bind_eq_some_inv read
  obtain ⟨_,_,_,read⟩ := bind_eq_some_inv read
  obtain ⟨_,_,_,read⟩ := bind_eq_some_inv read
  cases read
  exact V7Guard.layout first bits

theorem Single.width (s : Single k expected pb h shard pins) :
    h.active.size = k.sys.circuits.size := by
  rw [s.active]
  have shape := s.shape
  simp only [Stark.shapeOk,Bool.and_eq_true,beq_iff_eq] at shape
  exact shape.1.1.1.1.1.1.1.1.1.1.2

theorem Single.mask (s : Single k expected pb h shard pins)
    (body : Decoder.run bodyDecoder raw = some pb) :
    V7Guard.mask k.sys.circuits.size (Admissible.hasFixed k.sys) raw = true ↔
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true :=
  ((activity body s.headers).fixed k.sys s.width).trans (V7Raw.fixed_iff k.sys s.headers).symm

theorem core_iff (key : decodeV7Key vk = some k)
    (one : pb.batch.preamble.headers.size = 1) (claim : Digest64) :
    verifyBatchV7Core k.sys k.vkDigest64 claim pb = true ↔
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 (orderedClaims pb) = claim ∧
      canonical k.sys.fri pb = true ∧ typed k pb = true := by
  unfold verifyBatchV7Core
  dsimp only
  rw [(V7Key.decoded key).floor,one,pinned_eq key,claims_map,pow_map]
  have count : decide (0 < 1 && 1 ≤ hop3MaxShards) = true := by decide
  rw [count]
  simp only [Bool.and_eq_true,true_and,beq_iff_eq,and_assoc]
  rfl

theorem eligible_iff (key : decodeV7Key vk = some k) (cl : decodeClaims claims = some expected)
    (body : Decoder.run bodyDecoder raw = some pb) :
    (V7Guard.eligible k.sys raw = true ∧ verifyProtocolV7Bytes vk claims raw = true) ↔
      pb.batch.preamble.headers.size = 1 ∧ orderedClaims pb = expected ∧
      verifyBatchV7Core k.sys k.vkDigest64 (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 expected)
        pb = true := by
  rw [V7Guard.eligible,Bool.and_eq_true,one_iff body,and_assoc]
  refine and_congr_right fun one => ?_
  rw [core_iff key one,raw_one key cl body one]
  constructor
  · rintro ⟨mask,pow,h,shard,pins,s⟩
    have eq := (single_claims s.headers).trans s.claims
    exact ⟨eq,(s.mask body).mp mask,congrArg _ eq,pow,s.verified⟩
  · rintro ⟨eq,active,_,pow,yes⟩
    obtain ⟨h,shard,pins,s⟩ := one_shard one eq yes
    exact ⟨(s.mask body).mpr active,pow,h,shard,pins,s⟩

end Ix.Cert.Akita.Binding.V7Raw
