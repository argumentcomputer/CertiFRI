import CryptixProofs.CertiAkita.LinkDigestKey
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import Cryptix.CertiAkita.Fp128Codec
import Cryptix.CertiBlake2b.Proofs

/-!
# Physical BLAKE2b input labels for linked rounds

The label stores the exact 16-byte personalization and the concatenation
of length-prefixed byte strings. Its injectivity is a property of this
encoding. No injectivity of hash digests is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkDigest

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiFRI.P3.V7 (pushU64LE pushU64LE_size pushU64LE_injective_both)
open Fp128 (F le le_size)

def put (acc part : ByteArray) := pushU64LE acc part.size.toUInt64 ++ part

def payload (xs : List ByteArray) := xs.foldl put ByteArray.empty

def label (a : Addr) := ((tag a).toUTF8,payload (parts a))

def concrete (v : ByteArray × ByteArray) := hashWithPersonal v.1 v.2

theorem concrete_eq (s : String) (xs : List ByteArray) :
    concrete (s.toUTF8,payload xs) = toDigest (WideAir.hashParts s xs) := by
  apply toP3Digest_injective
  rw [concrete,hashWithPersonal_eq]
  exact (toP3Digest_ofP3Digest _).symm

theorem hash_label (a : Addr) : hash a = concrete (label a) :=
  (concrete_eq (tag a) (parts a)).symm

theorem put_size (a b : ByteArray) : (put a b).size = a.size + 8 + b.size := by
  rw [put,ByteArray.size_append,pushU64LE_size]

theorem put_inj {a b x y : ByteArray} (h : put a x = put b y)
    (fixed : a.size = b.size ∨ x.size = y.size) : a = b ∧ x = y := by
  have total := congrArg ByteArray.size h
  rw [put_size,put_size] at total
  unfold put at h
  have left := ByteArray.append_inj_left h (by rw [pushU64LE_size,pushU64LE_size]; omega)
  rw [left,ByteArray.append_right_inj] at h
  exact ⟨(pushU64LE_injective_both left).1,h⟩

private theorem low_byte : ∀ i : Fin 32, ((le 4 i.val)[0]?.getD 0).toNat = i.val := by
  decide +kernel

theorem index_inj {n : ℕ} (hn : n ≤ 32) {i j : Fin n} (h : le 4 i.val = le 4 j.val) :
    i = j := by
  have a := low_byte ⟨i.val,i.isLt.trans_le hn⟩
  have b := low_byte ⟨j.val,j.isLt.trans_le hn⟩
  exact Fin.ext (a.symm.trans ((congrArg (fun bs : ByteArray => (bs[0]?.getD 0).toNat) h).trans b))

private theorem scalar_inj {x y : F} (h : le 16 x.val = le 16 y.val) : x = y := by
  have e := Fp128.readScalar?_le x
  rw [h,Fp128.readScalar?_le] at e
  exact (Option.some.inj e).symm

theorem step_inj {x y : Message}
    (h : payload (parts (.inl x)) = payload (parts (.inl y))) : x = y := by
  change put (put (put .empty x.prev.toBytes) (le 4 x.index.val)) (body x) =
    put (put (put .empty y.prev.toBytes) (le 4 y.index.val)) (body y) at h
  obtain ⟨h,cs⟩ := put_inj h (.inr (by simp only [body,ByteArray.size_append,le_size]))
  obtain ⟨h,idx⟩ := put_inj h (.inr (by simp only [le_size]))
  obtain ⟨_,prev⟩ := put_inj h (.inl rfl)
  unfold body at cs
  have c0 := ByteArray.append_inj_left cs (by simp only [le_size])
  rw [c0,ByteArray.append_right_inj] at cs
  have hp := Digest64.toBytes_injective prev
  have hi := index_inj (n := 32) (by decide) idx
  have h0 := scalar_inj c0
  have h2 := scalar_inj cs
  cases x
  cases y
  rw [Message.mk.injEq]
  exact ⟨hp,hi,h0,h2⟩

theorem draw_inj {a b : (Unit × Digest64) × Fin 16}
    (h : payload (parts (.inr a)) = payload (parts (.inr b))) : a = b := by
  rcases a with ⟨⟨⟨⟩,x⟩,i⟩
  rcases b with ⟨⟨⟨⟩,y⟩,j⟩
  change put (put (put .empty x.toBytes) (le 4 3)) (le 4 i.val) =
    put (put (put .empty y.toBytes) (le 4 3)) (le 4 j.val) at h
  obtain ⟨h,idx⟩ := put_inj h (.inr (by simp only [le_size]))
  obtain ⟨h,_⟩ := put_inj h (.inr rfl)
  obtain ⟨_,prev⟩ := put_inj h (.inl rfl)
  rw [Digest64.toBytes_injective prev,index_inj (n := 16) (by decide) idx]

attribute [local irreducible] payload parts

theorem label_injective : Function.Injective label := by
  have apart : "IX.Akita.LStep01".toUTF8 ≠ "IX.Akita.LDraw01".toUTF8 := by decide +kernel
  intro u v h
  unfold label at h
  obtain ⟨personal,msg⟩ := Prod.mk.inj h
  rcases u with x|a <;> rcases v with y|b
  · exact congrArg Sum.inl (step_inj (x := x) (y := y) msg)
  · exact False.elim (apart personal)
  · exact False.elim (apart personal.symm)
  · exact congrArg Sum.inr (draw_inj (a := a) (b := b) msg)

end Cryptix.CertiAkita.LinkDigest
