import CheckV7KeyDigest
import Cryptix.CertiWHIR.Hop3Air

/-!
# Parameters authenticated by a decoded layout-8 verifying key

The header binds the extension degree and batching convention. The
embedded digest seeds the batch challenger. A separate authenticated
digest also commits to the FRI fields and preprocessing parameters.
The two floors below agree even on their special 136-query branch.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiWHIR.Hop3Air
open Ix.Cert.MultiStark.V7PureVerifier

theorem floor_eq (cap : Nat) (fri : FriParams) :
    meetsCdhz25FloorFri cap fri = meetsCdhz25FloorHop3 cap fri := rfl

theorem auth_eq {vk : ByteArray} {k : DecodedV7Key} (read : decodeV7Key vk = some k) :
    v7VkAuthDigest64OfKeyBytes vk = .ok (v7VkAuthDigest64Of k.sys k.vkDigest64) := by
  rw [v7VkAuthDigest64OfKeyBytes,read]
  rfl

theorem auth_iff (vk : ByteArray) (a : Digest64) :
    v7VkAuthDigest64OfKeyBytes vk = .ok a ↔
      ∃ k, decodeV7Key vk = some k ∧ v7VkAuthDigest64Of k.sys k.vkDigest64 = a := by
  constructor
  · intro h
    cases read : decodeV7Key vk with
    | none =>
      rw [v7VkAuthDigest64OfKeyBytes,read] at h
      cases h
    | some k =>
      rw [auth_eq read] at h
      exact ⟨k,rfl,Except.ok.inj h⟩
  · rintro ⟨k,read,rfl⟩
    exact auth_eq read

def paramsBytes (fri : FriParams) (count : Nat) : List UInt8 :=
  encU16 fri.logBlowup ++ encU16 0 ++ encU16 fri.logFinalPolyLen ++
  encU16 fri.maxLogArity ++ encU16 fri.numQueries ++ encU16 fri.commitPowBits ++
  encU16 fri.queryPowBits ++ encU16 1 ++ encU16 count

def headerBytes : List UInt8 := encU16 8 ++ encU16 5 ++ encU16 1

theorem params_length (fri : FriParams) (count : Nat) :
    (paramsBytes fri count).length = 18 := by
  simp only [paramsBytes,List.length_append,show ∀ n, (encU16 n).length = 2 from fun _ => rfl]

structure Facts (vk : ByteArray) (k : DecodedV7Key) : Prop where
  size : 88 ≤ vk.size
  header : vk.extract 0 6 = ByteArray.mk #[8,0,5,0,1,0]
  embedded : vk.extract 6 70 = k.vkDigest64.toBytes
  params : vk.extract 70 88 = ByteArray.mk (paramsBytes k.sys.fri k.sys.circuits.size).toArray
  count : 0 < k.sys.circuits.size ∧ k.sys.circuits.size < 65536
  indices : k.sys.preprocessedIndices.size = k.sys.circuits.size
  blowup : 1 ≤ k.sys.fri.logBlowup ∧ k.sys.fri.logBlowup ≤ twoAdicity
  pow : k.sys.fri.commitPowBits ≤ maxPowBits ∧ k.sys.fri.queryPowBits ≤ maxPowBits
  numQueries : k.sys.fri.numQueries < 65536
  degree : k.sys.maxLogDegree = twoAdicity - k.sys.fri.logBlowup
  floorFri : meetsCdhz25FloorFri 0 k.sys.fri = true
  floor : meetsCdhz25FloorHop3 0 k.sys.fri = true
  seed : k.seed = v7BatchSeedBytes 0 k.sys.fri
  auth : v7VkAuthDigest64OfKeyBytes vk = .ok (v7VkAuthDigest64Of k.sys k.vkDigest64)

private theorem slice {vk : ByteArray} {lo hi : Nat} (a b c : List UInt8)
    (data : vk.data.toList = a ++ (b ++ c)) (start : lo = a.length)
    (length : hi - lo = b.length) :
    vk.extract lo hi = ByteArray.mk b.toArray := by
  apply Cryptix.CertiBlake2b.byteArray_ext_toList
  rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,data,length,
    start,List.drop_left,List.take_left]

attribute [local irreducible] Digest64.toBytes paramsBytes

theorem raw {vk : ByteArray} {k : DecodedV7Key} {tail : List UInt8}
    (bytes : vk.data.toList = headerBytes ++ k.vkDigest64.toBytes.data.toList ++
      paramsBytes k.sys.fri k.sys.circuits.size ++ tail) :
    88 ≤ vk.size ∧ vk.extract 0 6 = ByteArray.mk #[8,0,5,0,1,0] ∧
    vk.extract 6 70 = k.vkDigest64.toBytes ∧
    vk.extract 70 88 = ByteArray.mk (paramsBytes k.sys.fri k.sys.circuits.size).toArray := by
  let digest := k.vkDigest64.toBytes.data.toList
  let fields := paramsBytes k.sys.fri k.sys.circuits.size
  have head : headerBytes.length = 6 := rfl
  have length : digest.length = 64 := k.vkDigest64.toBytes_length
  refine ⟨?_,?_,?_,?_⟩
  · rw [ByteArray.size,←Array.length_toList,bytes,List.length_append,List.length_append,
      List.length_append,head,k.vkDigest64.toBytes_length,params_length]
    omega
  · exact slice [] headerBytes (digest ++ fields ++ tail)
      (by simpa only [List.nil_append,List.append_assoc] using bytes) rfl rfl
  · have h := slice (vk := vk) (lo := 6) (hi := 70) headerBytes digest (fields ++ tail)
      (by simpa only [List.append_assoc] using bytes) rfl length.symm
    simpa only [digest,Array.toArray_toList] using h
  · exact slice (headerBytes ++ digest) fields tail (by rwa [←List.append_assoc])
      (by rw [List.length_append,head,length]) (params_length ..).symm

end Ix.Cert.Akita.V7Key
