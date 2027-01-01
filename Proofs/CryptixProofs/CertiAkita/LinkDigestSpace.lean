import CryptixProofs.CertiAkita.LinkDigest
import CryptixProofs.CertiWHIR.Qrom.WhirOracle

/-!
# Finite ambient space of personalized BLAKE2b-512 inputs

All 16-byte personalizations and all messages through the longest
seed input are represented. The variable message length is part of
the finite encoding, so trailing zero bytes are preserved. The four
linked families occupy a subset of the space. The oracle output here
is the concrete digest of the exact bytes, with no probability claim.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkDigest

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Cryptix.CertiWHIR.Qrom (BoundedBytes)
open Fp128 (le le_size)

structure Space where
  personal : ByteArray
  message : ByteArray
  personalSize : personal.size = 16
  messageBound : message.size ≤ 2^20 + 380
  deriving DecidableEq

def Space.label (x : Space) := (x.personal,x.message)

theorem Space.label_injective : Function.Injective Space.label := by
  rintro ⟨p,m,_,_⟩ ⟨q,n,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

private def code (x : Space) : BoundedBytes 16 × BoundedBytes (2^20 + 380) :=
  (BoundedBytes.ofByteArray x.personal x.personalSize.le,
    BoundedBytes.ofByteArray x.message x.messageBound)

instance spaceFinite : Fintype Space := Fintype.ofInjective code (by
  intro x y h
  obtain ⟨hp,hm⟩ := Prod.mk.inj h
  apply Space.label_injective
  exact Prod.ext
    (BoundedBytes.ofByteArray_injective x.personalSize.le y.personalSize.le hp)
    (BoundedBytes.ofByteArray_injective x.messageBound y.messageBound hm))

theorem Space.covers (p m : ByteArray) :
    (∃ x : Space, x.label = (p,m)) ↔ p.size = 16 ∧ m.size ≤ 2^20 + 380 := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨x.personalSize,x.messageBound⟩
  · rintro ⟨hp,hm⟩
    exact ⟨⟨p,m,hp,hm⟩,rfl⟩

def blake (x : Space) : Digest64 := hashWithPersonal x.personal x.message

theorem input_width (x : Space) :
    x.personal.size = 16 ∧ x.message.size ≤ 2^20 + 380 ∧ (blake x).toBytes.size = 64 :=
  ⟨x.personalSize,x.messageBound,(blake x).toBytes_size⟩

section
attribute [local irreducible] fullLabel

def place : FullAddr ↪ Space where
  toFun a := ⟨(fullLabel a).1,(fullLabel a).2,(fullLabel_size a).1,(fullLabel_size a).2⟩
  inj' := by
    intro x y h
    apply fullLabel_injective
    exact congrArg Space.label h

theorem place_label (a : FullAddr) : (place a).label = fullLabel a := rfl

theorem place_hash : blake ∘ place = fullHash := by
  funext a
  exact (fullHash_label a).symm

theorem distinct {a b : FullAddr} (ne : a ≠ b) :
    (place a).label ≠ (place b).label :=
  fun h => ne (place.injective (Space.label_injective h))

end

theorem place_start (s : Seed) :
    (place (.inl (.start s))).label =
      ("IX.Akita.LSeed01".toUTF8,payload [s.ctx,s.root.toBytes,s.air,le 4 s.nonce.val]) :=
  rfl

theorem place_bind (b : Bind) :
    (place (.inl (.bind b))).label =
      ("IX.Akita.LBody01".toUTF8,payload [b.seed.toBytes,b.reports]) :=
  rfl

theorem place_step (m : Message) :
    (place (.inl (.step m))).label =
      ("IX.Akita.LStep01".toUTF8,
        payload [m.prev.toBytes,le 4 m.index.val,le 16 m.c0.val ++ le 16 m.c2.val]) :=
  rfl

/-- Only the quadratic-round coordinate 3 is in the draw family.
Every possible trial, including the last one at index 15, is represented. -/
theorem place_draw (d : Digest64) (i : Fin 16) :
    (place (.inr (((),d),i))).label =
      ("IX.Akita.LDraw01".toUTF8,payload [d.toBytes,le 4 3,le 4 i.val]) :=
  rfl

def messageBytes : FullAddr → ℕ
  | .inl (.start s) => 380 + s.air.size
  | .inl (.bind _) => 17984
  | .inl (.step _) => 124
  | .inr _ => 96

theorem place_width (a : FullAddr) :
    (place a).personal.size = 16 ∧ (place a).message.size = messageBytes a := by
  refine ⟨(place a).personalSize,?_⟩
  rcases a with (s|b|m)|⟨⟨_,d⟩,i⟩
  · change (put (put (put (put .empty s.ctx) s.root.toBytes) s.air)
      (le 4 s.nonce.val)).size = 380 + s.air.size
    simp only [put_size,s.ctxSize,Digest64.toBytes_size,le_size,ByteArray.size_empty]
    omega
  · change (put (put .empty b.seed.toBytes) b.reports).size = 17984
    rw [put_size,put_size,b.size,Digest64.toBytes_size,ByteArray.size_empty]
  · change (put (put (put .empty m.prev.toBytes) (le 4 m.index.val)) (body m)).size = 124
    simp only [put_size,Digest64.toBytes_size,body,ByteArray.size_append,le_size,
      ByteArray.size_empty]
  · change (put (put (put .empty d.toBytes) (le 4 3)) (le 4 i.val)).size = 96
    simp only [put_size,Digest64.toBytes_size,le_size,ByteArray.size_empty]

end Cryptix.CertiAkita.LinkDigest
