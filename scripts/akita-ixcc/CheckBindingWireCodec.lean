import CheckBindingWireDecode

/-!
# Exact 160-byte representation of a one-row v7 aggregation batch

The decoder correspondence here holds without requiring a match
to any policy. The length words and each field word determine the
entire byte array, including all high bytes.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire

abbrev Row18 := Vector Goldilocks 18

private theorem word_bytes (x : UInt64) : encU64 x.toNat = word64Bytes x := by
  rw [word64Bytes_eq_encodeLittleEndian]
  rfl

def fields (xs : List Goldilocks) := xs.foldl Goldilocks.pushBytes ByteArray.empty

private theorem emitted (xs : List Goldilocks) (b : ByteArray) :
    (xs.foldl Goldilocks.pushBytes b).data.toList =
      b.data.toList ++ xs.flatMap encFelt := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,encFelt,word_bytes]
    change (pushWord64 b x.val).data.toList ++ _ = _
    rw [pushWord64_toList,List.append_assoc]

private theorem field_cons (x : Goldilocks) (xs : List Goldilocks) :
    fields (x :: xs) = pushWord64 .empty x.val ++ fields xs := by
  apply byteArray_ext_toList
  rw [byteArray_toList_append,pushWord64_toList,fields,fields,emitted,emitted,List.flatMap_cons,
    encFelt,word_bytes]
  simp

private theorem field_count (xs : List Goldilocks) : (fields xs).size = xs.length * 8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [field_cons,ByteArray.size_append,pushWord64_size,ByteArray.size_empty,ih,List.length_cons]
    omega

private theorem field_word (xs : List Goldilocks) (j : ℕ) (lt : j < xs.length) :
    word64 (fields xs) (8*j) = (xs[j]'lt).val := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    rw [field_cons]
    cases j with
    | zero => exact word64_pushWord64_suffix .empty _ _
    | succ j =>
      have size : (pushWord64 .empty x.val).size = 8 := by rw [pushWord64_size];rfl
      rw [word64_append_right (by rw [size];omega),size,
        show 8*(j+1)-8 = 8*j by omega,ih j (Nat.lt_of_succ_lt_succ lt)]
      rfl

private def counts := pushWord64 (pushWord64 .empty 1) 18

private theorem counts_size : counts.size = 16 := by rw [counts,pushWord64_size,pushWord64_size];rfl

theorem complete_bytes (r : Row18) :
    encodeClaims #[r.toArray] = counts ++ fields r.toArray.toList := by
  apply byteArray_ext_toList
  rw [byteArray_toList_append,counts,pushWord64_toList,pushWord64_toList,fields,emitted]
  have one : encU64 1 = word64Bytes 1 := word_bytes 1
  have len : encU64 18 = word64Bytes 18 := word_bytes 18
  simp [encodeClaims,encClaims,encVec,encMany,one,len,List.append_assoc]

def Represents (b : ByteArray) (r : Row18) :=
  b.size = 160 ∧ word64 b 0 = 1 ∧ word64 b 8 = 18 ∧
    ∀ i, read b i = (r.get i).val

theorem represents_encode (r : Row18) : Represents (encodeClaims #[r.toArray]) r := by
  rw [complete_bytes]
  refine ⟨?_,?_,?_,?_⟩
  · rw [ByteArray.size_append,counts_size,field_count,Array.length_toList,r.size_toArray]
  · rw [word64_append_left (by rw [counts_size];decide),counts,
      word64_pushWord64_lt (by rw [pushWord64_size];decide)]
    exact word64_pushWord64 .empty _
  · rw [word64_append_left (by rw [counts_size]),counts]
    exact word64_pushWord64 (pushWord64 .empty 1) _
  · intro i
    rw [read,word64_append_right (by rw [counts_size];omega),counts_size,
      Nat.add_sub_cancel_left,field_word _ _ (by simp),Array.getElem_toList]
    rfl

theorem bytes_ext {b c : ByteArray} (lb : b.size = 160) (lc : c.size = 160)
    (one : word64 b 0 = word64 c 0) (len : word64 b 8 = word64 c 8)
    (all : ∀ i, read b i = read c i) : b = c := by
  refine ByteArray.ext_getElem (lb.trans lc.symm) fun j hj hk => ?_
  have same : word64 b (8*(j/8)) = word64 c (8*(j/8)) := by
    cases e : j/8 with
    | zero => exact one
    | succ i =>
      cases i with
      | zero => exact len
      | succ i =>
        rw [show 8*i.succ.succ = 16+8*i by omega]
        exact all ⟨i,by omega⟩
  have entry := word64_eq_iff.mp same (j%8) (by omega)
  rw [Nat.div_add_mod,byteOrZero_eq_get hj,byteOrZero_eq_get hk] at entry
  exact entry

theorem decode_iff (b : ByteArray) (r : Row18) :
    decodeClaims b = some #[r.toArray] ↔ Represents b r := by
  constructor
  · intro ok
    rw [encoded_of_decode ok]
    exact represents_encode r
  · rintro ⟨size,one,len,words⟩
    obtain ⟨sz,a,c,vals⟩ := represents_encode r
    have eq := bytes_ext size sz (one.trans a.symm) (len.trans c.symm)
      (fun i => (words i).trans (vals i).symm)
    rw [eq]
    exact decodeClaims_encodeClaims _ (by simp [ClaimsWireOk])

theorem canonical_iff (b : ByteArray) :
    Canonical b ↔ ∃ r : Row18, decodeClaims b = some #[r.toArray] := by
  constructor
  · rintro ⟨size,one,len,range⟩
    let r : Row18 := Vector.ofFn (fun i => ⟨read b i,UInt64.lt_iff_toNat_lt.mpr (range i)⟩)
    refine ⟨r,(decode_iff b r).mpr ⟨size,one,len,?_⟩⟩
    intro i
    rw [show r.get i = _ from Fp128.get_ofFn _ i]
  · rintro ⟨r,ok⟩
    obtain ⟨size,one,len,words⟩ := (decode_iff b r).mp ok
    refine ⟨size,one,len,fun i => ?_⟩
    rw [words]
    exact Goldilocks.toNat_lt_order (r.get i)

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire
