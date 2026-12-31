import Cryptix.CertiBlake2b.P3Bridge
import CryptixProofs.CertiFRI.P3.V7TranscriptSound

/-!
# Actual v7 batch BLAKE2b addresses

The key retains the full pending input of an absorption and the full
machine counter on a squeeze. Personalization is an RFC parameter,
separate from the message. The proofs concern the inputs to the hash.
No injectivity of the returned digest is used.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7

inductive Key where
  | absorb (round : UInt64) (previous : Digest64) (pending : ByteArray)
  | squeeze (round : UInt64) (state : Digest64) (counter : UInt64)
  deriving DecidableEq

def domain : Key → Blake2bDomain
  | .absorb .. => .v7TranscriptAbsorbBatch
  | .squeeze .. => .v7TranscriptSqueezeBatch

def payload : Key → ByteArray
  | .absorb r d m => absorbMsg r d m
  | .squeeze r d i => squeezeMsg r d i

def preimage (k : Key) : ByteArray × ByteArray :=
  ((domain k).personalBytes,payload k)

def initialized (k : Key) : Digest64 × ByteArray :=
  ((domain k).initState,payload k)

private theorem separate {k l : Key} (role : domain k = domain l) (msg : payload k = payload l) :
    k = l := by
  cases k with
  | absorb r d b =>
    cases l with
    | absorb s e c =>
      obtain ⟨rfl,tail⟩ := Prod.mk.inj
        (absorbMsg_injective (a₁ := (r,d,b)) (a₂ := (s,e,c)) msg)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj tail
      rfl
    | squeeze => contradiction
  | squeeze r d i =>
    cases l with
    | absorb => contradiction
    | squeeze s e j =>
      obtain ⟨rfl,tail⟩ := Prod.mk.inj
        (squeezeMsg_injective (a₁ := (r,d,i)) (a₂ := (s,e,j)) msg)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj tail
      rfl

theorem preimage_injective : Function.Injective preimage :=
  fun _ _ h => separate (blake2bDomain_personalBytes_injective (congrArg Prod.fst h))
    (congrArg Prod.snd h)

theorem initialized_injective : Function.Injective initialized :=
  fun _ _ h => separate (blake2bDomain_initState_injective (congrArg Prod.fst h))
    (congrArg Prod.snd h)

theorem personal_size (k : Key) : (preimage k).1.size = 15 := by cases k <;> rfl

theorem absorb_size (r : UInt64) (d : Digest64) (m : ByteArray) :
    (payload (.absorb r d m)).size = 72 + m.size := absorbMsg_size ..

theorem squeeze_size (r : UInt64) (d : Digest64) (i : UInt64) :
    (payload (.squeeze r d i)).size = 80 := squeezeMsg_size ..

def concrete (k : Key) : Digest64 := (domain k).hashBytes (payload k)

theorem concrete_certi (k : Key) :
    concrete k = Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (Cryptix.CertiBlake2b.hashWithPersonal (preimage k).1 (preimage k).2) :=
  (Cryptix.CertiBlake2b.P3Bridge.hashWithPersonal_eq (domain k).personalBytes (payload k)).symm

theorem concrete_initialized (k : Key) :
    concrete k = Blake2b.hashWithInit (initialized k).1 (initialized k).2 := rfl

def initKey (seed : ByteArray) : Key := .absorb 0 V7Challenger.zeroDigest seed

def absorbKey (c : V7Challenger) : Key :=
  .absorb (c.round+1) c.state c.pending

/-- The offset is relative to the counter already in the supplied state. -/
def squeezeKey (c : V7Challenger) (i : Nat) : Key :=
  .squeeze c.round c.state (c.squeezeCtr + i.toUInt64)

theorem squeezes_one_block (c : V7Challenger) (i : Nat) :
    concrete (squeezeKey c i) =
      Blake2b.compress Blake2bDomain.v7TranscriptSqueezeBatch.initState
        (Blake2b.bytesBlock (payload (squeezeKey c i)) 0) 80 0 true :=
  v7_squeeze_single_compress _ _ _ _

end Cryptix.CertiAkita.V7.Physical
