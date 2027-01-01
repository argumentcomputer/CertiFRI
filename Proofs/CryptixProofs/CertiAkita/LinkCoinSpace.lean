import CryptixProofs.CertiAkita.LinkPathSecurity
import CryptixProofs.CertiAkita.LinkCoinGoldData
import CryptixProofs.CertiAkita.LinkCoinPostRow

/-!
# Digest rows in the common personalized BLAKE2b space

One oracle address denotes one digest. The row views collect the
actual indexed calls for the counting argument. The public transcript
does not encode a row as one hash.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space Key FullAddr place payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)
open Qrom.Chain (Row Address)

def parent (k : Key) := place (.inl k)

def counter (d : Digest64) (j i : ℕ) :=
  payload [d.toBytes,le 4 j,le 4 i]

theorem counter_size (d : Digest64) (j i : ℕ) : (counter d j i).size = 96 := by
  change (put (put (put .empty d.toBytes) (le 4 j)) (le 4 i)).size = 96
  simp only [put_size,Digest64.toBytes_size,ByteArray.size_empty,le_size]

theorem counter_inj {d e : Digest64} {j k : Fin 32} {i r : Fin 16}
    (h : counter d j.val i.val = counter e k.val r.val) :
    d = e ∧ j = k ∧ i = r := by
  change put (put (put .empty d.toBytes) (le 4 j.val)) (le 4 i.val) =
    put (put (put .empty e.toBytes) (le 4 k.val)) (le 4 r.val) at h
  obtain ⟨h,last⟩ := put_inj h (.inr (by simp only [le_size]))
  obtain ⟨h,coord⟩ := put_inj h (.inr (by simp only [le_size]))
  obtain ⟨_,digest⟩ := put_inj h (.inl rfl)
  exact ⟨Digest64.toBytes_injective digest,LinkDigest.index_inj (by decide) coord,
    LinkDigest.index_inj (by decide) last⟩

def address (tag : String) (len : tag.toUTF8.size = 16)
    (d : Digest64) (i : ℕ) : Space :=
  ⟨tag.toUTF8,counter d (i/16) (i%16),len,by rw [counter_size]; decide⟩

def goldPlace (d : Digest64) (i : Fin 80) : Space :=
  address "IX.Akita.LGold01" rfl d i.val

def postPlace (d : Digest64) (i : Fin 48) : Space :=
  address "IX.Akita.LDraw01" rfl d i.val

theorem gold_index (d : Digest64) (j : Fin 5) (i : Fin 16) :
    (goldPlace d (goldIndex j i)).label =
      ("IX.Akita.LGold01".toUTF8,counter d j.val i.val) := by
  change ("IX.Akita.LGold01".toUTF8,counter d ((16*j.val+i.val)/16) ((16*j.val+i.val)%16)) = _
  rw [show (16*j.val+i.val)/16 = j.val by omega,show (16*j.val+i.val)%16 = i.val by omega]

theorem post_index (d : Digest64) (j : Fin 3) (i : Fin 16) :
    (postPlace d (postIndex j i)).label =
      ("IX.Akita.LDraw01".toUTF8,counter d j.val i.val) := by
  change ("IX.Akita.LDraw01".toUTF8,counter d ((j.val*16+i.val)/16) ((j.val*16+i.val)%16)) = _
  rw [show (j.val*16+i.val)/16 = j.val by omega,show (j.val*16+i.val)%16 = i.val by omega]

theorem address_message (tag : String) (len : tag.toUTF8.size = 16)
    (d : Digest64) (i : ℕ) : (address tag len d i).message = counter d (i/16) (i%16) := rfl

attribute [local irreducible] counter payload
private theorem injective {n : ℕ} (bound : n ≤ 512) {i j : Fin n}
    {d e : Digest64} {tag : String} {len : tag.toUTF8.size = 16}
    (h : address tag len d i.val = address tag len e j.val) : d = e ∧ i = j := by
  have eq := congrArg Space.message h
  rw [address_message,address_message] at eq
  obtain ⟨same,a,b⟩ := counter_inj (d := d) (e := e) (j := ⟨i.val/16,by omega⟩)
    (k := ⟨j.val/16,by omega⟩) (i := ⟨i.val%16,by omega⟩) (r := ⟨j.val%16,by omega⟩)
    eq
  have hi : i.val/16 = j.val/16 := congrArg Fin.val a
  have hj : i.val%16 = j.val%16 := congrArg Fin.val b
  exact ⟨same,Fin.ext (by omega)⟩

theorem gold_inj {i j : Fin 80} {d e : Digest64}
    (h : goldPlace d i = goldPlace e j) : d = e ∧ i = j :=
  injective (by decide) h

theorem post_inj {i j : Fin 48} {d e : Digest64}
    (h : postPlace d i = postPlace e j) : d = e ∧ i = j :=
  injective (by decide) h

/-- The two sets of draws share their personalization. Their coordinate
numbers separate them even for identical initial and step digests. -/
theorem post_ne_draw (d : Digest64) (i : Fin 48) (e : Digest64) (r : Fin 16) :
    postPlace d i ≠ place (.inr (((),e),r)) := by
  intro same
  have eq := congrArg Space.label same
  rw [LinkDigest.place_draw] at eq
  have left : (postPlace d i).label = ("IX.Akita.LDraw01".toUTF8,counter d (i.val/16) (i.val%16)) := rfl
  rw [left] at eq
  have sameMsg : counter d (i.val/16) (i.val%16) = counter e 3 r.val := by
    have raw := (Prod.mk.inj eq).2
    unfold counter at raw ⊢
    exact raw
  have bad := (counter_inj (j := ⟨i.val/16,by omega⟩) (k := ⟨3,by decide⟩)
    (i := ⟨i.val%16,by omega⟩) (r := r) sameMsg).2.1
  have : i.val/16 = 3 := congrArg Fin.val bad
  omega

/-- A second discriminator distinguishes the seed from the signs. -/
def code (v : ByteArray) : ℕ :=
  (v[10]?.getD 0).toNat * 2 + (v[11]?.getD 0).toNat

def tagCode (v : Space) := code v.personal

theorem parent_code (k : Key) :
    tagCode (parent k) = 267 ∨ tagCode (parent k) = 243 ∨ tagCode (parent k) = 282 := by
  cases k with
  | start => exact .inl rfl
  | bind => exact .inr (.inl rfl)
  | step => exact .inr (.inr rfl)

private theorem drawTag : code "IX.Akita.LDraw01".toUTF8 = 250 := by decide +kernel
private theorem goldTag : code "IX.Akita.LGold01".toUTF8 = 253 := by decide +kernel

theorem draw_code (d : Digest64) (i : Fin 16) :
    tagCode (place (.inr (((),d),i))) = 250 := by
  change code (place (.inr (((),d),i))).label.1 = 250
  rw [LinkDigest.place_draw]
  exact drawTag

theorem gold_code (d : Digest64) (i : Fin 80) : tagCode (goldPlace d i) = 253 := by
  have tag : (goldPlace d i).personal = "IX.Akita.LGold01".toUTF8 := rfl
  rw [tagCode,tag,goldTag]

theorem post_code (d : Digest64) (i : Fin 48) : tagCode (postPlace d i) = 250 := by
  have tag : (postPlace d i).personal = "IX.Akita.LDraw01".toUTF8 := rfl
  rw [tagCode,tag,drawTag]

structure Stream (k : ℕ) where
  label : Digest64 → Fin (k+1) → Space
  injective : ∀ {d e i j}, label d i = label e j → d = e ∧ i = j
  apart : ∀ d i a, label d i ≠ parent a

def goldStream : Stream 79 where
  label := goldPlace
  injective := gold_inj
  apart d i a h := by
    have eq := congrArg tagCode h
    rw [gold_code] at eq
    have := parent_code a
    omega

def postStream : Stream 47 where
  label := postPlace
  injective := post_inj
  apart d i a h := by
    have eq := congrArg tagCode h
    rw [post_code] at eq
    have := parent_code a
    omega

variable {k : ℕ} (s : Stream k)

def Stream.view (H : Hash) (d : Digest64) : Row k := fun i => H (s.label d i)

def Stream.embed : Address Key k ↪ Space where
  toFun
    | .inl a => parent a
    | .inr (((),d),i) => s.label d i
  inj' := by
    rintro (a|⟨⟨⟨⟩,d⟩,i⟩) (b|⟨⟨⟨⟩,e⟩,j⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj (place.injective h))
    · exact False.elim (s.apart e j a h.symm)
    · exact False.elim (s.apart d i b h)
    · obtain ⟨rfl,rfl⟩ := s.injective h
      rfl

end Cryptix.CertiAkita.LinkCoin
