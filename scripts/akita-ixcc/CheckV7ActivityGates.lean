import CheckV7Core
import CheckV7HeaderGates

/-!
# Physical one-shard and activity checks over fp128

The raw batch begins with two little-endian u64 lengths followed
by one byte per circuit. Compare all sixteen length bytes and bind
each flag to zero or one. A circuit with a fixed trace must be active.
The inputs to these equations come from the raw batch and decoded key.

On arbitrary bytes these equations also require the entire mask
and Boolean flags. The standalone guard can skip optional bytes.
The decoder supplies their presence and canonicality on actual batches.
Raw STARK verification remains a separate check.
-/

namespace Ix.Cert.Akita.Binding.V7Raw.ActivityGates

open Cryptix.CertiAkita
open Cryptix.CertiAkita.Fp128 (F q)
open Cryptix.CertiBlake2b (byteOrZero byteOrZero_eq_get)
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiWHIR.Hop3Air (verifyBatchV7Core)
open Ix.Cert.MultiStark.V7PureVerifier
open V7Envelope.HeaderGates
open private equal flag from CheckV7HeaderGates
open private shardHeader64Dec from Ix.Cert.MultiStark.V7PureVerifier
open scoped Fin.CommRing

abbrev Octets := Fin 8 → F

structure Wires (n : ℕ) where
  available : F
  headerCount : Octets
  maskLength : Octets
  activity : Fin n → F
  required : Fin n → F

def octets (b : ByteArray) : Octets := fun i => fp (byteOrZero b i.val).toNat

def channels (n : ℕ) (required : ℕ → Bool) (raw : ByteArray) : Wires n where
  available := fp (min raw.size (16+n))
  headerCount := octets (raw.extract 0 8)
  maskLength := octets (raw.extract 8 16)
  activity := fun i => fp (byteOrZero raw (16+i.val)).toNat
  required := fun i => if required i.val then 1 else 0

def input (k : DecodedV7Key) (raw : ByteArray) : Wires k.sys.circuits.size :=
  channels k.sys.circuits.size (Admissible.hasFixed k.sys) raw

def wordGates (w : Octets) (n : ℕ) : List F :=
  List.ofFn fun i => w i - octets ⟨(encU64 n).toArray⟩ i

variable {n : ℕ}

def bitGates (w : Wires n) : List F :=
  List.ofFn fun i => w.activity i * (w.activity i - 1)

def fixedGates (w : Wires n) : List F :=
  List.ofFn fun i => w.required i * (w.activity i - 1)

def gates (w : Wires n) : List F :=
  (w.available - fp (16+n)) :: (wordGates w.headerCount 1 ++
    wordGates w.maskLength n ++ bitGates w ++ fixedGates w)

theorem count (w : Wires n) : (gates w).length = 17 + 2*n := by
  simp only [gates,List.length_cons,List.length_append,wordGates,bitGates,fixedGates,
    List.length_ofFn]
  omega

private theorem vanish {k : ℕ} (f : Fin k → F) :
    (∀ z ∈ List.ofFn f, z = 0) ↔ ∀ i, f i = 0 := by
  simp only [List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i,rfl⟩,fun h _ ⟨i,e⟩ => e ▸ h i⟩

private theorem byte_eq (x y : UInt8) : fp x.toNat - fp y.toNat = 0 ↔ x = y :=
  (equal (x.toNat_lt.trans (by decide)) (y.toNat_lt.trans (by decide))).trans UInt8.toNat_inj

theorem word_iff {b : ByteArray} (size : b.size = 8) (v : ℕ) :
    (∀ z ∈ wordGates (octets b) v, z = 0) ↔ b = ByteArray.mk (encU64 v).toArray := by
  rw [wordGates,vanish]
  simp only [octets,byte_eq]
  constructor
  · intro h
    have len : (ByteArray.mk (encU64 v).toArray).size = 8 := by
      rw [ByteArray.size,List.size_toArray];rfl
    apply Cryptix.CertiBlake2b.byteArray_ext_getElem (size.trans len.symm)
    intro i hi hj
    exact (byteOrZero_eq_get hi).symm.trans
      ((h ⟨i,hi.trans_eq size⟩).trans (byteOrZero_eq_get hj))
  · rintro rfl i
    rfl

def Flags (n : ℕ) (raw : ByteArray) :=
  ∀ i < n, raw.data[16+i]? = some 0 ∨ raw.data[16+i]? = some 1

private theorem observed {raw : ByteArray} (long : 16+n ≤ raw.size) (i : Fin n) :
    raw.data[16+i.val]? = some (byteOrZero raw (16+i.val)) := by
  have h : 16+i.val < raw.size := by omega
  rw [Array.getElem?_eq_getElem h,byteOrZero_eq_get h]
  rfl

private theorem low (x : UInt8) : x ≤ 1 ↔ x = 0 ∨ x = 1 := by
  change x.toNat ≤ 1 ↔ _
  rw [← UInt8.toNat_inj,← UInt8.toNat_inj]
  change x.toNat ≤ 1 ↔ x.toNat = 0 ∨ x.toNat = 1
  omega

private theorem bits_iff (required : ℕ → Bool) (raw : ByteArray)
    (long : 16+n ≤ raw.size) :
    (∀ z ∈ bitGates (channels n required raw), z = 0) ↔ Flags n raw := by
  simp only [bitGates,vanish,channels,flag,low]
  constructor
  · intro h i hi
    rw [observed long ⟨i,hi⟩,Option.some.injEq,Option.some.injEq]
    exact h ⟨i,hi⟩
  · intro h i
    have eq := h i.val i.isLt
    rw [observed long i,Option.some.injEq,Option.some.injEq] at eq
    exact eq

private theorem active_iff (required : ℕ → Bool) (raw : ByteArray)
    (long : 16+n ≤ raw.size) :
    (∀ z ∈ fixedGates (channels n required raw), z = 0) ↔
      (List.range n).all (fun i => V7Guard.active raw i || !(required i)) = true := by
  simp only [fixedGates,vanish,channels,List.all_eq_true,List.mem_range,V7Guard.active]
  have each (i : Fin n) :
      (if required i.val then (1 : F) else 0) * (fp (byteOrZero raw (16+i.val)).toNat - 1) = 0 ↔
        (raw.data[16+i.val]? == some 1 || !(required i.val)) = true := by
    rw [observed long i]
    cases required i.val
    · simp
    · simp only [ite_true,one_mul,Bool.not_true,Bool.or_false,beq_iff_eq,Option.some.injEq]
      exact byte_eq _ 1
  exact ⟨fun h i hi => (each ⟨i,hi⟩).mp (h _),fun h i => (each i).mpr (h i.val i.isLt)⟩

/-- Underlying byte statement, valid even for a malformed proof.
It makes the extra requirements on optional mask positions visible. -/
theorem physical_iff (small : n < 65536) (required : ℕ → Bool) (raw : ByteArray) :
    (∀ z ∈ gates (channels n required raw), z = 0) ↔
      16+n ≤ raw.size ∧ V7Guard.count raw = true ∧
      V7Guard.mask n required raw = true ∧ Flags n raw := by
  have fits : 16+n < q := Nat.lt_trans (show 16+n < 65552 by omega) (by decide)
  have len : (channels n required raw).available - fp (16+n) = 0 ↔ 16+n ≤ raw.size := by
    change fp (min raw.size (16+n)) - _ = _ ↔ _
    rw [equal ((min_le_right _ _).trans_lt fits) fits]
    omega
  rw [gates,List.forall_mem_cons,len]
  apply and_congr_right
  intro long
  have first : (raw.extract 0 8).size = 8 := by rw [ByteArray.size_extract];omega
  have second : (raw.extract 8 16).size = 8 := by rw [ByteArray.size_extract];omega
  rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_append,
    bits_iff required raw long,active_iff required raw long,
    V7Guard.count,V7Guard.mask,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  dsimp only [channels]
  rw [word_iff first,word_iff second]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,⟨b,d⟩,c⟩,fun ⟨a,⟨b,d⟩,c⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

variable {raw vk claims : ByteArray} {k : DecodedV7Key} {pb : Body} {h : Header}
    {v : Array Bool} {expected : Array (Array Goldilocks)}

/-- Recover the u64 bound from the original vector decoder. The wire
length alone would determine only the low 64 bits of an arbitrary Nat. -/
private theorem width_fit (body : Decoder.run bodyDecoder raw = some pb)
    (one : pb.batch.preamble.headers = #[h]) : h.active.size < 18446744073709551616 := by
  obtain ⟨_,read⟩ := headers body
  rw [one] at read
  obtain ⟨_,_,read⟩ := V7Guard.first read
  unfold shardHeader64Dec at read
  obtain ⟨active,_,bits,rest⟩ := bind_eq_some_inv read
  obtain ⟨_,_,_,rest⟩ := bind_eq_some_inv rest
  obtain ⟨_,_,_,rest⟩ := bind_eq_some_inv rest
  obtain ⟨_,_,_,rest⟩ := bind_eq_some_inv rest
  cases rest
  obtain ⟨len,_,word,items⟩ := bind_eq_some_inv bits
  have size : active.size = len :=
    by simpa only [Array.size_empty,Nat.zero_add] using V7Guard.many_count items
  exact size.symm ▸ (u64_reads word).1

private theorem declared (key : decodeV7Key vk = some k)
    (body : Decoder.run bodyDecoder raw = some pb) (one : pb.batch.preamble.headers = #[h])
    (mask : V7Guard.mask k.sys.circuits.size (Admissible.hasFixed k.sys) raw = true) :
    h.active.size = k.sys.circuits.size := by
  have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp mask).1
  rw [(activity body one).length] at same
  have bytes := congrArg (fun b => b.data.toList) same
  dsimp only at bytes
  have small := (V7Key.decoded key).count.2
  have actual := u64_inverts _ (width_fit body one) []
  rw [bytes] at actual
  exact (Prod.mk.inj (Option.some.inj
    (actual.symm.trans (u64_inverts k.sys.circuits.size (by omega) [])))).1

theorem observed_flag (layout : V7Guard.Layout raw v) (i : ℕ) (inside : i < v.size) :
    raw.data[16+i]? = some (V7Guard.flag (v.getD i false)) := by
  obtain ⟨tail,data⟩ := layout
  have first : (encU64 1).length = 8 := rfl
  have second : (encU64 v.size).length = 8 := rfl
  rw [← Array.getElem?_toList,data,List.getElem?_append_right (by rw [first];omega),
    first,List.getElem?_append_right (by rw [second];omega),second,
    show 16+i-8-8 = i by omega,
    List.getElem?_append_left (by simpa only [List.length_map,Array.length_toList]),
    List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem inside,
    ← Array.getElem_eq_getD (h := inside)]
  rfl

theorem physical (layout : V7Guard.Layout raw v) : 16+v.size ≤ raw.size ∧ Flags v.size raw := by
  constructor
  · obtain ⟨tail,data⟩ := layout
    rw [ByteArray.size,←Array.length_toList (xs := raw.data),data,List.length_append,List.length_append,
      List.length_append,List.length_map,Array.length_toList (xs := v),
      show (encU64 1).length = 8 from rfl,show (encU64 v.size).length = 8 from rfl]
    omega
  · intro i hi
    rw [observed_flag layout i hi]
    cases v.getD i false <;> simp [V7Guard.flag]

/-- Before verification, the two decoders suffice to turn the shape
guard into exact equations on the original raw preamble. -/
theorem eligible_iff (key : decodeV7Key vk = some k)
    (body : Decoder.run bodyDecoder raw = some pb) :
    (∀ z ∈ gates (input k raw), z = 0) ↔ V7Guard.eligible k.sys raw = true := by
  rw [input,physical_iff (V7Key.decoded key).count.2,V7Guard.eligible,Bool.and_eq_true]
  constructor
  · exact fun ⟨_,one,mask,_⟩ => ⟨one,mask⟩
  · rintro ⟨one,mask⟩
    obtain ⟨hdr,hs⟩ := Array.size_eq_one_iff.mp ((one_iff body).mp one)
    have facts := physical (activity body hs)
    rw [declared key body hs mask] at facts
    exact ⟨facts.1,one,mask,facts.2⟩

theorem core_iff (key : decodeV7Key vk = some k) (cl : decodeClaims claims = some expected)
    (body : Decoder.run bodyDecoder raw = some pb) :
    ((∀ z ∈ gates (input k raw), z = 0) ∧ verifyProtocolV7Bytes vk claims raw = true) ↔
      pb.batch.preamble.headers.size = 1 ∧ orderedClaims pb = expected ∧
      verifyBatchV7Core k.sys k.vkDigest64
        (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 expected) pb = true := by
  rw [eligible_iff key body]
  exact V7Raw.eligible_iff key cl body

/-- Full raw verification itself produces the exact decoding witness. -/
theorem verified_iff (key : decodeV7Key vk = some k) (cl : decodeClaims claims = some expected)
    (raw : ByteArray) :
    ((∀ z ∈ gates (input k raw), z = 0) ∧ verifyProtocolV7Bytes vk claims raw = true) ↔
      ∃ pb, Decoder.run bodyDecoder raw = some pb ∧
        pb.batch.preamble.headers.size = 1 ∧ orderedClaims pb = expected ∧
        verifyBatchV7Core k.sys k.vkDigest64
          (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 expected) pb = true := by
  constructor
  · intro h
    obtain ⟨_,_,p,_,_,read,_⟩ := (raw_iff ..).mp h.2
    exact ⟨p,read,(core_iff key cl read).mp h⟩
  · rintro ⟨p,read,h⟩
    exact (core_iff key cl read).mpr h

/-- The equations plus the actual verifier require exactly one
header, proof and pin row, with every physical activity byte agreeing
with the proof's mask and each fixed trace active. -/
theorem single_iff (key : decodeV7Key vk = some k) (cl : decodeClaims claims = some expected)
    (body : Decoder.run bodyDecoder raw = some pb) :
    ((∀ z ∈ gates (input k raw), z = 0) ∧ verifyProtocolV7Bytes vk claims raw = true) ↔
      canonical k.sys.fri pb = true ∧
      ∃ h shard pins, Single k expected pb h shard pins ∧
        V7Guard.Layout raw h.active ∧ h.active.size = k.sys.circuits.size ∧
        ∀ i < k.sys.circuits.size,
          raw.data[16+i]? = some (V7Guard.flag (shard.active.getD i false)) ∧
          (Admissible.hasFixed k.sys i = true → shard.active.getD i false = true) := by
  rw [eligible_iff key body,V7Guard.eligible,Bool.and_eq_true,one_iff body]
  constructor
  · rintro ⟨⟨one,mask⟩,rawOK⟩
    obtain ⟨pow,h,shard,pins,s⟩ := (raw_one key cl body one).mp rawOK
    have layout := activity body s.headers
    have fixed := s.fixed_iff.mp ((s.mask body).mp mask)
    refine ⟨pow,h,shard,pins,s,layout,s.width,?_⟩
    intro i hi
    have b := observed_flag layout i (hi.trans_eq s.width.symm)
    rw [s.active] at b
    exact ⟨b,fixed i hi⟩
  · rintro ⟨pow,h,shard,pins,s,_,_,physical⟩
    have one : pb.batch.preamble.headers.size = 1 := by rw [s.headers]; rfl
    have mask := (s.mask body).mpr (s.fixed_iff.mpr fun i hi => (physical i hi).2)
    exact ⟨⟨one,mask⟩,(raw_one key cl body one).mpr ⟨pow,h,shard,pins,s⟩⟩

end Ix.Cert.Akita.Binding.V7Raw.ActivityGates
