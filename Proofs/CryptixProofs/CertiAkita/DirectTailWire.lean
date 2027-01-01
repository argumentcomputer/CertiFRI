import Cryptix.CertiAkita.DirectTailReader
import CryptixProofs.CertiAkita.DirectRangeFrame

/-!
# Identifying the packed-tail claim and header from the physical prior

The point bytes sit between the first 256-byte row and a fixed
suffix containing both selector coordinates, the evaluation and
the entire 64-byte session. Equal framed priors recover the whole
claim. At a fixed profile the canonical reader then recovers the
opening row, next row and energy. No digest injectivity is assumed.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open TraceLine (Claim Selector points_injective)
open QuadProduct (encodeRow encodeRow_size)
open Cryptix.CertiBlake2b (Digest64)
open DigitCheck (frame_size frame_nil frame_inj)
open Fp128 (le le_size)

private theorem suffix_cut {a b c d : ByteArray} (eq : a ++ b = c ++ d)
    (size : b.size = d.size) : a = c ∧ b = d := by
  have total := congrArg ByteArray.size eq
  rw [ByteArray.size_append,ByteArray.size_append] at total
  have same := ByteArray.append_inj_left eq (by omega)
  rw [same,ByteArray.append_right_inj] at eq
  exact ⟨same,eq⟩

theorem claim_bytes_inj {p q : Claim} (eq : p.bytes = q.bytes) : p = q := by
  unfold Claim.bytes at eq
  obtain ⟨a,session⟩ := suffix_cut eq (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  obtain ⟨b,value⟩ := suffix_cut a (by rw [QuadField.encode_size,QuadField.encode_size])
  obtain ⟨c,high⟩ := suffix_cut b (by rw [QuadField.encode_size,QuadField.encode_size])
  obtain ⟨d,low⟩ := suffix_cut c (by rw [QuadField.encode_size,QuadField.encode_size])
  have row := ByteArray.append_inj_left d (by rw [encodeRow_size,encodeRow_size])
  rw [row,ByteArray.append_right_inj] at d
  have cm : p.cm = q.cm := Option.some.inj
    (((image_iff ..).mpr rfl).symm.trans ((image_iff ..).mpr row))
  have sel : p.sel = q.sel := Selector.mk.injEq .. |>.mpr
    ⟨QuadField.encode_injective low,QuadField.encode_injective high⟩
  exact Claim.mk.injEq .. |>.mpr ⟨cm,points_injective d,sel,
    QuadField.encode_injective value,Digest64.toBytes_injective session⟩

theorem claim_size (p : Claim) : p.bytes.size = 416 + 32*p.point.length := by
  simp only [Claim.bytes,ByteArray.size_append,encodeRow_size,fields_size,
    QuadField.encode_size,Digest64.toBytes_size]
  omega

theorem header_bytes_size (h : Header) : h.bytes.size = headerBytes := by
  simp only [Header.bytes,ByteArray.size_append,encodeRow_size,le_size]
  rfl

theorem prior_size_exact (h : Header) : h.prior.size = 1000 + 32*h.prev.point.length := by
  simp only [Header.prior,frame_size,frame_nil,header_bytes_size,claim_size,le_size,
    show "IX.Akita.Nrg1603".toUTF8.size = 16 by rfl,headerBytes]
  omega

variable {a : Profile} {prev : Claim} {raw : ByteArray} {h k : Header}

theorem header_fields (ok : header? a prev raw = some h) :
    h.prev = prev ∧ h.a = a ∧ h.energy ≤ maxEnergy a ∧ h.bytes = raw ∧ Valid a prev := by
  obtain ⟨_,shape,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,checked,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at shape checked
  split at shape
  · next valid =>
    split at checked
    · next yes => exact ⟨rfl,rfl,yes.1,yes.2,valid.1⟩
    · cases checked
  · cases shape

theorem header_exact (ok : header? a prev raw = some h) :
    header? a h.prev h.bytes = some h ∧ h.prev = prev ∧ h.a = a ∧
    h.energy ≤ maxEnergy a ∧ h.bytes = raw ∧ Valid a prev := by
  have fields := header_fields ok
  exact ⟨by rw [fields.1,fields.2.2.2.1];exact ok,fields⟩

theorem prior_size (ok : header? a h.prev h.bytes = some h) : h.prior.size ≤ 32768 := by
  rw [prior_size_exact,(header_fields ok).2.2.2.2.1]
  cases a <;> decide +kernel

theorem prior_fields (room : h.prior.size ≤ 32768) (eq : h.prior = k.prior) :
    h.prev = k.prev ∧ h.bytes = k.bytes ∧ Tail.variables h.a = Tail.variables k.a := by
  have fit : h.prior.size ≤ DigitCheck.limit := room.trans (by decide)
  unfold Header.prior at fit eq
  have pieces := frame_inj fit eq
  simp only [List.cons.injEq] at pieces
  obtain ⟨_,input,body,n,_⟩ := pieces
  have short (x : Profile) : Tail.variables x < 2^32 := by cases x <;> decide +kernel
  exact ⟨claim_bytes_inj input,body,DigitCheck.layout_word (short _) (short _) n⟩

theorem prior_inj (left : header? a h.prev h.bytes = some h)
    (right : header? a k.prev k.bytes = some k) (eq : h.prior = k.prior) : h = k := by
  obtain ⟨prior,body,_⟩ := prior_fields (prior_size left) eq
  rw [prior,body] at left
  exact Option.some.inj (left.symm.trans right)

end Cryptix.CertiAkita.Direct.Tail
