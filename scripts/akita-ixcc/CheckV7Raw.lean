import Batteries.Tactic.OpenPrivate
import Ix.Cert.MultiStark.V7PureVerifier
import Cryptix.CertiWHIR.Hop3Air

/-!
# Ix raw protocol-v7 verifier at its typed batch boundary

The proof aliases the private definitions of the imported verifier.
A successful byte verification exposes all three exact decodings,
the shard check, the ordered claim arrays, the PoW check and the
original pinned batch verification. The state map below retains the
challenger's failure bit as well as its transcript.
-/

set_option autoImplicit false

namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiWHIR
open Ix.Cert.MultiStark.V7PureVerifier

open private V7ChState V7ChState.mk V7ChState.inner V7ChState.ok
  v7Challenger v7BatchInit pinnedBatch64With prunedPaths64Dec v7BatchClaims
  v7PowWitnessesCanonical from Ix.Cert.MultiStark.V7PureVerifier

abbrev State := V7ChState
abbrev Body := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  (PrunedPaths Digest64) (PrunedPaths Digest64)

def mkState (c : V7Challenger) (valid : Bool) : State := V7ChState.mk c valid
def inner (s : State) := V7ChState.inner s
def ok (s : State) := V7ChState.ok s
def challenger : Challenger State Goldilocks GoldilocksExt5 Digest64 := v7Challenger

def initial (seed : ByteArray) (vkDigest64 : Digest64) : State :=
  v7BatchInit seed vkDigest64 .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch

def bodyDecoder : Decoder Body := pinnedBatch64With prunedPaths64Dec
def orderedClaims (pb : Body) := v7BatchClaims pb
def canonical (fri : FriParams) (pb : Body) := v7PowWitnessesCanonical fri pb

def typed (k : DecodedV7Key) (pb : Body) :=
  verifyBatchPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
    challenger (initial k.seed k.vkDigest64) k.sys pb

theorem claims_map (pb : Body) : orderedClaims pb = Hop3Air.v7BatchClaims pb := rfl

theorem pow_map (fri : FriParams) (pb : Body) :
    canonical fri pb = Hop3Air.v7PowWitnessesCanonical fri pb := rfl

def lift (s : State) : Hop3Air.V7BatchChState := ⟨inner s,ok s⟩

theorem observe_map (s : State) (o : Observation Goldilocks GoldilocksExt5 Digest64) :
    Hop3Air.v7BatchChallenger.observe (lift s) o = lift (challenger.observe s o) := by
  obtain ⟨c,flag⟩ := s
  cases flag <;> cases o <;> rfl

theorem ext_map (s : State) :
    Hop3Air.v7BatchChallenger.sampleExt (lift s) =
      ((challenger.sampleExt s).1,lift (challenger.sampleExt s).2) := by
  obtain ⟨c,flag⟩ := s
  cases flag
  · rfl
  · simp only [lift,inner,ok,challenger,v7Challenger,Hop3Air.v7BatchChallenger]
    cases V7Challenger.sampleExt5Aux 64 c with
    | mk _ v => cases v <;> rfl

theorem bits_map (s : State) (b : Nat) :
    Hop3Air.v7BatchChallenger.sampleBits (lift s) b =
      ((challenger.sampleBits s b).1,lift (challenger.sampleBits s b).2) := by
  obtain ⟨c,flag⟩ := s
  cases flag <;> rfl

theorem ok_map (s : State) : Hop3Air.v7BatchChallenger.ok (lift s) = challenger.ok s := rfl

theorem initial_map (seed : ByteArray) (vkDigest64 : Digest64) :
    Hop3Air.v7BatchInit seed vkDigest64 = lift (initial seed vkDigest64) := rfl

attribute [local irreducible] decodeV7Key decodeClaims run verifyBatchPinned
  v7BatchClaims v7PowWitnessesCanonical v7BatchInit v7Challenger

theorem raw_iff (vk claims proof : ByteArray) :
    verifyProtocolV7Bytes vk claims proof = true ↔
      ∃ (k : DecodedV7Key) (expected : Array (Array Goldilocks)) (pb : Body),
        decodeV7Key vk = some k ∧ decodeClaims claims = some expected ∧
        run bodyDecoder proof = some pb ∧
        Ix.Cert.V7.validBatchShards .fp5 pb.batch.preamble.headers.size = true ∧
        orderedClaims pb = expected ∧ canonical k.sys.fri pb = true ∧ typed k pb = true := by
  unfold verifyProtocolV7Bytes bodyDecoder
  cases decodeV7Key vk <;> cases decodeClaims claims <;>
    cases run (pinnedBatch64With prunedPaths64Dec) proof <;>
    simp [Bool.and_eq_true,orderedClaims,canonical,typed,initial,challenger,and_assoc]

end Ix.Cert.Akita.Binding.V7Raw
