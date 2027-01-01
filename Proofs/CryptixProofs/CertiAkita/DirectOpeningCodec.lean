import Cryptix.CertiAkita.DirectClaimExact
import Cryptix.CertiAkita.DirectOpeningV1
import CryptixProofs.CertiAkita.QuadProductCodec

/-!
# Field-2 interchange and caller-selected arithmetic

Round trips include the independent public prefix, actual payload
root, every extension coordinate and the complete session. The
integrated path can only return the front end's own result.
-/

namespace Cryptix.CertiAkita.Direct

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (p F E)
open QuadProduct (encodeRow encodeRow_at encodeRow_size)
open Fp128 (le le_size)

theorem geometry (a : Profile) :
    a.width*a.width*1024 = 2^a.nv ∧ 0 < a.width ∧
    a.capacity ≤ QuadSetup.capacity ∧
    8*(4*a.width)*256 ≤ a.capacity ∧ 32768 ≤ a.capacity ∧
    (size a = 1288 ∨ size a = 1352) := by
  cases a <;> decide +kernel

theorem header_size (x : Input) : x.preamble.size = 232 := by
  have tag (a : Profile) : a.tag.toUTF8.size = 8 := by cases a <;> rfl
  simp only [Input.preamble,ByteArray.size_append,tag,le_size,Digest64.toBytes_size]
  rfl

theorem fields_size (zs : List E) : (points zs).size = 32*zs.length := by
  induction zs with
  | nil => rfl
  | cons x xs ih => rw [points,ByteArray.size_append,QuadField.encode_size,ih,List.length_cons];omega

theorem request_size {x : Input} {q : OpeningRequestV1} (len : q.point.length = x.profile.nv) :
    (q.bytes x).size = size x.profile := by
  simp only [OpeningRequestV1.bytes,ByteArray.size_append,fields_size,header_size,len,
    QuadField.encode_size,Digest64.toBytes_size,size]
  omega

theorem image_iff (cm : ByteArray) (row : Image) :
    readImage? cm = some row ↔ cm = encodeRow row := by
  constructor
  · intro h
    unfold readImage? at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,last⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj last
    unfold guard at ok
    split at ok
    · assumption
    · cases ok
  · rintro rfl
    have eq : (Vector.ofFn fun i : Fin 16 =>
        (Fp128.readBounded? p (encodeRow row) (16*i.val)).getD 0) = row := by
      apply Vector.ext
      intro j hj
      have h := (QuadField.limb_iff ..).mpr (encodeRow_at row ⟨j,hj⟩)
      rw [Vector.getElem_ofFn,h,Option.getD_some]
      rfl
    have len : (encodeRow row).size = 256 := encodeRow_size _
    simp only [readImage?,guard,ite_eq_left len,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,eq,ite_true]

theorem readPoints_at (b : ByteArray) (zs : List E) (i : Nat)
    (eq : b.extract i (i+32*zs.length) = points zs) :
    readPoints b zs.length i = some zs := by
  induction zs generalizing i with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons,points] at eq
    have live := congrArg ByteArray.size eq
    rw [ByteArray.size_extract,ByteArray.size_append,QuadField.encode_size,fields_size] at live
    rw [ByteArray.extract_eq_extract_append_extract (i+32) (by omega) (by omega)] at eq
    have head := ByteArray.append_inj_left eq (by rw [ByteArray.size_extract,QuadField.encode_size];omega)
    rw [head,ByteArray.append_right_inj,show i+32*(zs.length+1) = i+32+32*zs.length by omega] at eq
    rw [List.length_cons,readPoints,(QuadField.read_iff ..).mpr head]
    simp only [Option.bind_eq_bind,Option.bind_some,ih _ eq,Option.pure_def]

private theorem middle (a b c : ByteArray) {i j : Nat} (start : i = a.size)
    (stop : j = a.size + b.size) : (a ++ b ++ c).extract i j = b := by
  have eq : (a ++ b ++ c).extract 0 j = a ++ b :=
    ByteArray.extract_append_eq_left (stop.trans ByteArray.size_append.symm)
  have cut := congrArg (fun x : ByteArray => x.extract i j) eq
  rw [ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,Nat.min_self] at cut
  exact cut.trans (ByteArray.extract_append_eq_right start stop)

variable {x : Input} {q : OpeningRequestV1} {cm b : ByteArray} {row : Image}

theorem parse_canonical (h : Valid x row q) :
    readV1? x (encodeRow row) (q.bytes x) = some q := by
  have len := h.2.2
  let first := x.preamble ++ q.root.toBytes
  let mid := first ++ points q.point
  have fsize : first.size = 296 := by
    unfold first
    rw [ByteArray.size_append,header_size,Digest64.toBytes_size]
  have msize : mid.size = 296+32*x.profile.nv := by
    unfold mid
    rw [ByteArray.size_append,fsize,fields_size,len]
  have rootEq : (q.bytes x).extract 232 296 = q.root.toBytes := by
    rw [OpeningRequestV1.bytes,ByteArray.append_assoc,ByteArray.append_assoc]
    apply middle
    · exact (header_size _).symm
    · rw [header_size,Digest64.toBytes_size]
  have pointEq : readPoints (q.bytes x) x.profile.nv 296 = some q.point := by
    rw [← len]
    apply readPoints_at
    rw [OpeningRequestV1.bytes,ByteArray.append_assoc]
    exact middle first _ _ fsize.symm (by rw [fsize,fields_size])
  have sess : (q.bytes x).extract (296+32*x.profile.nv) (296+32*x.profile.nv+64) =
      q.session.toBytes := middle mid _ _ msize.symm (by rw [msize,Digest64.toBytes_size])
  have value : QuadField.read? (q.bytes x) (296+32*x.profile.nv+64) = some q.value := by
    apply (QuadField.read_iff ..).mpr
    have d : (mid ++ q.session.toBytes).size = 296+32*x.profile.nv+64 := by
      rw [ByteArray.size_append,msize,Digest64.toBytes_size]
    exact ByteArray.extract_append_eq_right d.symm (by rw [d,QuadField.encode_size])
  have sizeOk : x.allowed ∧ (q.bytes x).size = size x.profile := ⟨h.1,request_size len⟩
  have image := (image_iff _ row).mpr rfl
  cases q
  simp only [readV1?,guard,ite_eq_left sizeOk,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    image,rootEq,sess,Digest64.ofBytes?_toBytes,pointEq,value,h,true_and,ite_true]

theorem readV1_iff : readV1? x cm b = some q ↔
    ∃ row, cm = encodeRow row ∧ Valid x row q ∧ q.bytes x = b := by
  constructor
  · intro h
    unfold readV1? at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,guarded,last⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj last
    unfold guard at guarded
    split at guarded
    · next yes => exact ⟨row,(image_iff ..).mp ok,yes⟩
    · cases guarded
  · rintro ⟨row,rfl,ok,rfl⟩
    exact parse_canonical ok

theorem derive_iff {f : Front} :
    derive? f x cm b = some q ↔ ∃ row,
      cm = encodeRow row ∧ b.size = x.arithmeticSize ∧
      f x b (root x row) = some q ∧ Valid x row q := by
  constructor
  · intro h
    unfold derive? at h
    obtain ⟨_,fit,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,actual,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,checked,last⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj last
    unfold guard at fit checked
    split at fit
    · next sizeOk =>
      split at checked
      · next ok => exact ⟨row,(image_iff ..).mp read,sizeOk.2,actual,ok⟩
      · cases checked
    · cases fit
  · rintro ⟨row,rfl,len,actual,h⟩
    have image := (image_iff _ row).mpr rfl
    simp only [derive?,guard,ite_eq_left (show x.allowed ∧ b.size = x.arithmeticSize from ⟨h.1,len⟩),
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,image,actual,ite_eq_left h]

end Cryptix.CertiAkita.Direct
