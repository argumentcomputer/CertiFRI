import CryptixProofs.CertiAkita.V7PhysicalKey
import CryptixProofs.CertiAkita.V7Merkle
import CryptixProofs.CertiAkita.PairedPublicReplay

/-!
# One BLAKE2b input space for the v7 inner proof and APQ2

Use the actual 512-bit initial state after RFC parameter processing
and the whole message. This accounts for zero padding and truncation
of personalization strings. Injectivity below concerns distinct labels,
with no assumption about equality of hash outputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired

abbrev Key := Public.Domain ⊕ Merkle.Query ⊕ Physical.Key
abbrev Label := Digest64 × ByteArray
abbrev Reply := Cryptix.CertiBlake2b.Digest64
abbrev Table := Label → Reply

def label : Key → Label
  | .inl k => (Blake2b.initState512 Public.freshDomain,Family.serialize k)
  | .inr (.inl k) => ((Merkle.domain k).initState,Merkle.payload k)
  | .inr (.inr k) => Physical.initialized k

def concrete (v : Label) : Reply := ofP3Digest (Blake2b.hashWithInit v.1 v.2)

theorem apart (q : Merkle.Query) (t : Physical.Key) :
    (Merkle.domain q).initState ≠ (Physical.domain t).initState := by
  intro e
  have eq := blake2bDomain_initState_injective e
  cases q <;> cases t <;> contradiction

theorem apart_merkle (q : Merkle.Query) :
    Blake2b.initState512 Public.freshDomain ≠ (Merkle.domain q).initState := by
  cases q
  · exact (by decide +kernel : Blake2b.initState512 Public.freshDomain ≠
      Blake2bDomain.v7MerkleLeaf.initState)
  · exact (by decide +kernel : Blake2b.initState512 Public.freshDomain ≠
      Blake2bDomain.v7MerkleCompress.initState)

theorem apart_transcript (k : Physical.Key) :
    Blake2b.initState512 Public.freshDomain ≠ (Physical.domain k).initState := by
  cases k
  · exact (by decide +kernel : Blake2b.initState512 Public.freshDomain ≠
      Blake2bDomain.v7TranscriptAbsorbBatch.initState)
  · exact (by decide +kernel : Blake2b.initState512 Public.freshDomain ≠
      Blake2bDomain.v7TranscriptSqueezeBatch.initState)

attribute [local irreducible] Family.serialize Merkle.payload Physical.payload Blake2b.initState512

theorem injective : Function.Injective label := by
  rintro (a|q|k) (b|r|l) h
  · exact congrArg Sum.inl (Family.serialize_injective (congrArg Prod.snd h))
  · exact False.elim (apart_merkle r (congrArg Prod.fst h))
  · exact False.elim (apart_transcript l (congrArg Prod.fst h))
  · exact False.elim (apart_merkle q (congrArg Prod.fst h.symm))
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) (Merkle.initialized_injective h)
  · exact False.elim (apart q l (congrArg Prod.fst h))
  · exact False.elim (apart_transcript k (congrArg Prod.fst h.symm))
  · exact False.elim (apart r k (congrArg Prod.fst h.symm))
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Physical.initialized_injective h)

def publicPart (H : Table) : Public.Hash := fun a => H (label (.inl a))

def merklePart (H : Table) (q : Merkle.Query) :=
  toP3Digest (H (label (.inr (.inl q))))

def transcriptPart (H : Table) (k : Physical.Key) :=
  toP3Digest (H (label (.inr (.inr k))))

theorem public_eq : publicPart concrete = Family.concrete := by
  funext a
  apply toP3Digest_injective
  rw [publicPart,concrete,toP3Digest_ofP3Digest,Family.concrete,hashWithPersonal_eq]
  rfl

theorem merkle_eq : merklePart concrete = Merkle.physical := by
  funext q
  rw [merklePart,concrete,toP3Digest_ofP3Digest]
  rfl

theorem transcript_eq : transcriptPart concrete = Physical.concrete := by
  funext k
  rw [transcriptPart,concrete,toP3Digest_ofP3Digest]
  rfl

theorem hash_certi (x : Label) :
    concrete x = Cryptix.CertiBlake2b.hashWithInit (ofP3Digest x.1) x.2 := by
  apply toP3Digest_injective
  rw [concrete,toP3Digest_ofP3Digest,hashWithInit_eq,toP3Digest_ofP3Digest]

end Cryptix.CertiAkita.V7.WireHash
