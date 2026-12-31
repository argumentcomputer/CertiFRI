import Cryptix.CertiAkita.FirstFoldWire
import Cryptix.CertiAkita.QuadraticResponseCodec

/-!
# Exact parsing and re-encoding of a direct opening

The verifier has no caller-supplied length fields. The tag fixes the
partial payload length. Every remaining byte must belong to the sparse
response. Successful parsing therefore determines the entire suffix.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128
open Fp128.QuadraticResponse (Bounded sparseEncode sparseDecode? sparse_iff)

private theorem join (b : ByteArray) (n : Nat) :
    b.extract 0 n ++ b.extract n b.size = b := by
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    ByteArray.extract_zero_max_size]

private theorem flag (short : Bool) (rest : ByteArray) :
    short? (tag short ++ rest) = short := by
  have h : 0 < (tag short).size := by rw [tag_size]; decide
  have ht : 0 < (tag short ++ rest).size := by rw [ByteArray.size_append]; omega
  rw [short?,getElem?_pos (tag short ++ rest) 0 ht,ByteArray.getElem_append_left h]
  cases short <;> rfl

theorem re_assemble (b : ByteArray) (o : Opening) (h : decode? b = some o) :
    Bounded o.z ∧ encode o = b := by
  unfold decode? at h
  obtain ⟨msg,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  next tagEq =>
    obtain ⟨es,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨bound,suffix⟩ := (sparse_iff ..).mp hz
    obtain ⟨short,parts⟩ := (partial_iff ..).mp he
    rw [bne_iff_ne] at tagEq
    have ht := Decidable.byContradiction tagEq
    refine ⟨bound,?_⟩
    simp only [encode,coefficients,← (QuadraticRoot.decode_iff ..).mp hm,
      ← (images_iff ..).mp hx, ← short, ← parts, suffix, ← ht, join]

theorem parse_encode (o : Opening) (h : Bounded o.z) :
    decode? (encode o) = some o := by
  have msg := (QuadraticRoot.decode_iff _ o.msg).mpr rfl
  have xs := (images_iff _ o.inputs).mpr rfl
  have tagLen := (tag_size (compact o.partials)).symm
  have parts := (partial_iff (compact o.partials) (partialBytes o.partials) o.partials).mpr
    ⟨rfl,rfl⟩
  have z := (sparse_iff _ o.z).mpr ⟨h,rfl⟩
  have imageLen : 65536 = (images o.inputs).size := (words_size (pair o.inputs)).symm
  have msgLen := (QuadraticRoot.encode_size o.msg).symm
  have partLen := (partial_size o.partials).symm
  simp only [decode?,encode,coefficients,ByteArray.extract_append_eq_left msgLen,
    ByteArray.extract_append_eq_right msgLen ByteArray.size_append,msg,bind,Option.bind_some,
    ByteArray.extract_append_eq_left imageLen,
    ByteArray.extract_append_eq_right imageLen ByteArray.size_append,xs,flag,
    ByteArray.extract_append_eq_left tagLen,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    ByteArray.extract_append_eq_right tagLen ByteArray.size_append,
    ByteArray.extract_append_eq_left partLen,
    ByteArray.extract_append_eq_right partLen ByteArray.size_append,parts,z,pure]

theorem decode_iff (b : ByteArray) (o : Opening) :
    decode? b = some o ↔ Bounded o.z ∧ encode o = b :=
  ⟨re_assemble b o,fun ⟨h,e⟩ => e ▸ parse_encode o h⟩

theorem split_frame (b : ByteArray) (h : admitted b = true) (o : Opening)
    (decoded : decode? (opening b) = some o) : b = frame (air b) o := by
  have hdr := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  rw [frame, ← hdr, (decode_iff .. |>.mp decoded).2,air,opening,join,body,join]

theorem pieces (p : ByteArray) (len : p.size = byteSize 9) (o : Opening) :
    air (frame p o) = p ∧ opening (frame p o) = encode o ∧
      (frame p o).extract 0 4 = header := by
  have hdr : 4 = header.size := by decide +kernel
  rw [frame,air,opening,body,ByteArray.extract_append_eq_left hdr,
    ByteArray.extract_append_eq_right hdr ByteArray.size_append,
    ByteArray.extract_append_eq_left len.symm,
    ByteArray.extract_append_eq_right len.symm ByteArray.size_append]
  exact ⟨rfl,rfl,rfl⟩

/-- At this row count constant partials leave room for 18 nonempty
response columns. Dense partials leave room for five. -/
theorem fits (p : ByteArray) (len : p.size = byteSize 9) (o : Opening) :
    (frame p o).size < 100000 ↔
      QuadraticResponse.active o.z ≤ if compact o.partials then 18 else 5 := by
  rw [size _ len, QuadraticResponse.sparse_size, partialSize]
  unfold QuadraticResponse.columnSize
  split <;> omega

end Cryptix.CertiAkita.OuterAir.FirstFold
