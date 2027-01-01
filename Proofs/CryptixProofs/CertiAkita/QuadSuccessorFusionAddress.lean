import CryptixProofs.CertiAkita.QuadSuccessorFusionDirections

/-!
# Query labels for a single batched opening

A prefix contains the six sections consumed by the range verifier.
Both the batching draw and every degree-two message bind these
sections. The first four-byte nonce is followed by one 68-byte row
per variable and a final 32-byte witness evaluation.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space payload put put_size put_inj)
open Fp128 (le le_size)
open Qrom (Prover probability xor)
open RangeSum (PacketData)
open scoped Classical

structure Prior where
  packet : PacketData
  profile : Profile
  ctx : packet.bundle.packet.ctx.size = 280
  source : packet.bundle.packet.cm.size = 256
  tail : packet.bundle.packet.tail.size = QuadWire.size profile.nv + 32 + 256
  head : packet.bundle.extension.size = extra profile
  wire : packet.proof.size = RangeSum.proofSize profile
  cap : packet.bundle.packet.size + packet.bundle.extension.size + packet.proof.size < 100000

def Prior.parts (p : Prior) :=
  let b := p.packet.bundle.packet
  [b.ctx,b.cm,b.air,b.tail,p.packet.bundle.extension,p.packet.proof,le 8 p.profile.nv]

theorem prior_size (p : Prior) : (payload p.parts).size < 100064 := by
  have cap := p.cap
  unfold QuadRoot.Packet.size at cap
  simp only [payload,Prior.parts,List.foldl,put_size,le_size,ByteArray.size_empty]
  omega

theorem prior_injective {p q : Prior} (same : payload p.parts = payload q.parts) : p = q := by
  simp only [payload,Prior.parts,List.foldl] at same
  obtain ⟨e,nv⟩ := put_inj same (.inr (by rw [le_size,le_size]))
  have shape := RangeSum.profile_inj nv
  obtain ⟨e,wire⟩ := put_inj e (.inr (by rw [p.wire,q.wire,shape]))
  obtain ⟨e,ext⟩ := put_inj e (.inr (by rw [p.head,q.head,shape]))
  obtain ⟨e,tail⟩ := put_inj e (.inr (by rw [p.tail,q.tail,shape]))
  obtain ⟨e,air⟩ := put_inj e (.inl (by simp only [put_size,p.ctx,q.ctx,p.source,q.source]))
  obtain ⟨e,cm⟩ := put_inj e (.inr (p.source.trans q.source.symm))
  have ctx := (put_inj e (.inl rfl)).2
  have packet : p.packet = q.packet := by
    change PacketData.mk ⟨⟨_,_,_,_⟩,_⟩ _ = PacketData.mk ⟨⟨_,_,_,_⟩,_⟩ _
    rw [ctx,cm,air,tail,ext,wire]
  cases p
  cases q
  simp_all only

abbrev Nonce := Fin (2^32)

structure Step where
  low : E
  high : E
  nonce : Nonce

def size (a : Profile) := 4 + 68*Radix16.variables a + 32

theorem width (a : Profile) :
    Radix16.variables a ≤ 29 ∧ (size a = 1940 ∨ size a = 2008) := by
  cases a <;> decide +kernel

def tag := "IX.Akita.QFus016"

structure KeyData where
  prior : Prior
  first : Bool
  alpha : E
  claim : E
  point : List L
  low : E
  high : E
  nonce : Nonce
  bounded : point.length ≤ 29

def KeyData.parts (z : KeyData) :=
  [payload z.prior.parts,QuadField.encode z.alpha,QuadField.encode z.claim,
    coordinates (z.point.map QuadField.equiv.symm),QuadField.encode z.low,
    QuadField.encode z.high,le 8 z.point.length,le 1 (if z.first then 1 else 0),le 4 z.nonce.val]

theorem size_bound (z : KeyData) : (payload z.parts).size ≤ 2^20 + 380 := by
  have h := prior_size z.prior
  have n := z.bounded
  simp only [KeyData.parts,payload,List.foldl,put_size,le_size,coordinates_size,
    QuadField.encode_size,List.length_map,ByteArray.size_empty]
  unfold payload at h
  omega

def addr (z : KeyData) : Space := ⟨tag.toUTF8,payload z.parts,rfl,size_bound z⟩

theorem tag_code (z : KeyData) : LinkCoin.tagCode (addr z) = 257 := by
  change LinkCoin.code tag.toUTF8 = _
  decide +kernel

theorem recover_data {z t : KeyData} (same : addr z = addr t) :
    z.prior = t.prior ∧ z.first = t.first ∧ z.alpha = t.alpha ∧ z.claim = t.claim ∧
      z.point = t.point ∧ z.low = t.low ∧ z.high = t.high := by
  have e := congrArg Space.message same
  change payload z.parts = payload t.parts at e
  simp only [payload,KeyData.parts,List.foldl] at e
  obtain ⟨e,_⟩ := put_inj e (.inr (by rw [le_size,le_size]))
  obtain ⟨e,k⟩ := put_inj e (.inr (by rw [le_size,le_size]))
  have first {b c : Bool} (h : le 1 (if b then 1 else 0) = le 1 (if c then 1 else 0)) : b = c := by
    cases b <;> cases c <;> first | rfl | exact False.elim ((by decide +kernel : _ ≠ _) h)
  obtain ⟨e,n⟩ := put_inj e (.inr (by rw [le_size,le_size]))
  have l := z.bounded
  have r := t.bounded
  have len : z.point.length = t.point.length := congrArg Fin.val (QuadLane.index_injective
    (i:=⟨z.point.length,by omega⟩) (j:=⟨t.point.length,by omega⟩) n)
  obtain ⟨e,high⟩ := put_inj e (.inr (by rw [QuadField.encode_size,QuadField.encode_size]))
  obtain ⟨e,low⟩ := put_inj e (.inr (by rw [QuadField.encode_size,QuadField.encode_size]))
  obtain ⟨e,xs⟩ := put_inj e (.inr (by rw [coordinates_size,coordinates_size,
    List.length_map,List.length_map,len]))
  obtain ⟨e,claim⟩ := put_inj e (.inr (by rw [QuadField.encode_size,QuadField.encode_size]))
  obtain ⟨e,alpha⟩ := put_inj e (.inr (by rw [QuadField.encode_size,QuadField.encode_size]))
  obtain ⟨_,prior⟩ := put_inj e (.inl rfl)
  exact ⟨prior_injective prior, first k,QuadField.encode_injective alpha,
    QuadField.encode_injective claim,List.map_injective_iff.mpr QuadField.equiv.symm.injective
      (coordinates_injective xs),QuadField.encode_injective low,QuadField.encode_injective high⟩

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
