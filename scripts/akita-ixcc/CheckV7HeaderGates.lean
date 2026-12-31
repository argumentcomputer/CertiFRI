import CheckV7EnvelopePolicy
import CheckV7KeyDecoded
import CryptixProofs.CertiAkita.OuterBlake

/-!
# Transparent v7 header as fp128 residuals

The inputs to these equations are physical bytes, decoded key fields
and the computed digest of the decoded claims. No branch delegates
header acceptance to a Boolean checker. One saturated length equation,
twelve equations for the first thirteen bytes and two sets of sixty-four
digest equations give 141 residuals. The two query bytes are joined by
one little-endian equation. Only the low flag bit is free.

The surrounding equivalences retain the key and claim decoders and the
existing raw body verifier. These equations alone implement neither
the key checks nor the hash computation nor STARK verification.
-/

namespace Ix.Cert.Akita.Binding.V7Envelope
namespace HeaderGates

open Cryptix.CertiAkita.Fp128 (F q)
open Cryptix.CertiBlake2b (byteOrZero byteOrZero_eq_get)
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Ix.Cert.MultiStark.V7PureVerifier
open scoped Fin.CommRing

abbrev Claims := Array (Array Goldilocks)
abbrev Octets := Fin 64 → F

structure Wires where
  len : F
  head : Fin 13 → F
  keyBytes : Octets
  claimBytes : Octets
  keyDigest : Octets
  claimDigest : Octets
  blowup : F
  queries : F
  queryPow : F
  arity : F
  finalLen : F

def fp (x : ℕ) : F := Fin.ofNat q x
def image (b : ByteArray) : Octets := fun i => fp (byteOrZero b i.val).toNat

/-- No witness values. The bounded length preserves every short input
even if the original array length is larger than the field modulus. -/
def input (k : DecodedV7Key) (words : Claims) (e : ByteArray) : Wires where
  len := fp (min e.size 141)
  head := fun i => fp (byteOrZero e i.val).toNat
  keyBytes := image (e.extract 13 77)
  claimBytes := image (e.extract 77 141)
  keyDigest := image k.vkDigest64.toBytes
  claimDigest := image (v7ClaimDigest64 words)
  blowup := fp k.sys.fri.logBlowup
  queries := fp k.sys.fri.numQueries
  queryPow := fp k.sys.fri.queryPowBits
  arity := fp k.sys.fri.maxLogArity
  finalLen := fp k.sys.fri.logFinalPolyLen

def prefixGates (w : Wires) : List F :=
  [w.head 0 - fp 0xF9, w.head 1 - fp 0, w.head 2 - fp 0, w.head 3 - fp 6,
   w.head 4 - fp 5, w.head 5 - w.blowup,
   w.head 6 + fp 256 * w.head 7 - w.queries, w.head 8 - w.queryPow,
   w.head 9 - w.arity, w.head 10 - w.finalLen,
   w.head 11 * (w.head 11 - 1), w.head 12 - fp 0]

def digestGates (x y : Octets) : List F := List.ofFn fun i => x i - y i

def gates (w : Wires) : List F :=
  (w.len - fp 141) :: (prefixGates w ++
    digestGates w.keyBytes w.keyDigest ++ digestGates w.claimBytes w.claimDigest)

theorem count (w : Wires) : (gates w).length = 141 := by
  simp [gates,prefixGates,digestGates]

private theorem equal {a b : ℕ} (ha : a < q) (hb : b < q) : fp a - fp b = 0 ↔ a = b := by
  rw [sub_eq_zero,fp,fp,Fin.ext_iff,Fin.val_ofNat,Fin.val_ofNat,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem length_iff (k : DecodedV7Key) (words : Claims) (e : ByteArray) :
    (input k words e).len - fp 141 = 0 ↔ 141 ≤ e.size := by
  change fp (min e.size 141) - fp 141 = 0 ↔ _
  rw [equal ((min_le_right _ _).trans_lt (by decide)) (by decide)]
  omega

private theorem octet (x : UInt8) : x.toNat < q :=
  x.toNat_lt.trans (by decide)

theorem digest_iff {a b : ByteArray} (ha : a.size = 64) (hb : b.size = 64) :
    (∀ z ∈ digestGates (image a) (image b), z = 0) ↔ a = b := by
  simp only [digestGates,List.mem_ofFn]
  constructor
  · intro gates
    apply Cryptix.CertiBlake2b.byteArray_ext_getElem (ha.trans hb.symm)
    intro i hi hj
    have eq := (equal (octet _) (octet _)).mp (gates _ ⟨⟨i,hi.trans_eq ha⟩,rfl⟩)
    exact (byteOrZero_eq_get hi).symm.trans ((UInt8.toNat_inj.mp eq).trans (byteOrZero_eq_get hj))
  · rintro rfl _ ⟨i,rfl⟩
    exact sub_self _

private theorem flag (x : UInt8) :
    fp x.toNat * (fp x.toNat - 1) = 0 ↔ x ≤ 1 := by
  have small := octet x
  have val : (fp x.toNat).val = x.toNat := Nat.mod_eq_of_lt small
  change _ ↔ x.toNat ≤ 1
  constructor
  · intro h
    rcases Cryptix.CertiAkita.Fp128.mul_eq_zero _ _ h with zero | one
    · rw [zero] at val
      exact Nat.le_trans (Nat.le_of_eq val.symm) (by decide)
    · rw [sub_eq_zero.mp one] at val
      exact Nat.le_of_eq val.symm
  · intro h
    rcases show x.toNat = 0 ∨ x.toNat = 1 by omega with hz|ho
    · rw [hz];rfl
    · rw [ho];rfl

private theorem query (lo hi : UInt8) {n : ℕ} (bound : n < 65536) :
    fp lo.toNat + fp 256 * fp hi.toNat - fp n = 0 ↔ lo.toNat + 256 * hi.toNat = n := by
  have eq : fp lo.toNat + fp 256 * fp hi.toNat = fp (lo.toNat + 256 * hi.toNat) := by
    apply Fin.ext
    simp [fp,Fin.val_add,Fin.val_mul]
  have fit : lo.toNat + 256 * hi.toNat < 65536 := by
    have := lo.toNat_lt
    have := hi.toNat_lt
    omega
  rw [eq,equal (fit.trans (by decide)) (bound.trans (by decide))]

private theorem byte {e : ByteArray} (long : 141 ≤ e.size) (i : Fin 13) :
    byteOrZero e i.val = e.get! i.val := by
  have fit : i.val < e.size := by omega
  rw [byteOrZero_eq_get fit]
  cases e with
  | mk bytes => exact (getElem!_pos bytes i.val fit).symm

private def Prefix (k : DecodedV7Key) (e : ByteArray) :=
  (e.get! 0).toNat = 0xF9 ∧ (e.get! 1).toNat = 0 ∧ (e.get! 2).toNat = 0 ∧
  (e.get! 3).toNat = 6 ∧ (e.get! 4).toNat = 5 ∧
  (parameters e).logBlowup = k.sys.fri.logBlowup ∧
  (parameters e).numQueries = k.sys.fri.numQueries ∧
  (parameters e).queryPowBits = k.sys.fri.queryPowBits ∧
  (parameters e).maxLogArity = k.sys.fri.maxLogArity ∧
  (parameters e).logFinalPolyLen = k.sys.fri.logFinalPolyLen ∧
  e.get! 11 ≤ 1 ∧ (e.get! 12).toNat = 0

variable {vk claims : ByteArray} {k : DecodedV7Key} {words : Claims}

private theorem ranges (f : V7Key.Facts vk k) :
    k.sys.fri.logBlowup < q ∧ k.sys.fri.queryPowBits < q ∧ k.sys.fri.maxLogArity < q ∧
    k.sys.fri.logFinalPolyLen < q ∧ k.sys.fri.maxLogArity ≠ 1 ∧ k.sys.fri.commitPowBits = 0 := by
  have h := f.floorFri
  simp only [meetsCdhz25FloorFri,V7.meetsCdhz25Floor,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have : 28 < q := by decide
  omega

private theorem prefix_iff (f : V7Key.Facts vk k) (words : Claims)
    (e : ByteArray) (long : 141 ≤ e.size) :
    (∀ z ∈ prefixGates (input k words e), z = 0) ↔ Prefix k e := by
  obtain ⟨lb,pow,arity,len,_⟩ := ranges f
  simp only [prefixGates,input,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,byte long]
  rw [equal (octet _) (by decide), equal (octet _) (by decide),
    equal (octet _) (by decide),equal (octet _) (by decide),equal (octet _) (by decide),
    equal (octet _) lb,query _ _ f.numQueries,equal (octet _) pow,
    equal (octet _) arity,equal (octet _) len,flag,equal (octet _) (by decide)]
  rfl

private theorem fresh {e : ByteArray} (long : 141 ≤ e.size)
    (first : (e.get! 0).toNat = 0xF9) {n : ℕ} {b : ByteArray}
    (positive : 0 < n) (other : byteOrZero b 0 ≠ 0xF9) : e.extract 0 n ≠ b := by
  intro same
  apply other
  rw [←same, Cryptix.CertiBlake2b.byteOrZero_extract_lt (by omega)]
  exact (byte long 0).trans (UInt8.toNat_inj.mp first)

private theorem as_guards (read : decodeV7Key vk = some k)
    (word : decodeClaims claims = some words) (e : ByteArray) (long : 141 ≤ e.size)
    (pre : Prefix k e) (key : e.extract 13 77 = k.vkDigest64.toBytes)
    (claim : e.extract 77 141 = v7ClaimDigest64 words) : Guards vk claims e := by
  obtain ⟨tag,zero,major,minor,deg,lb,n,pow,arity,len,flags,salt⟩ := pre
  have f := V7Key.decoded read
  obtain ⟨_,_,_,_,contractive,cpow⟩ := ranges f
  have floor : V7.meetsCdhz25Floor (parameters e) = true := by
    have h := f.floorFri
    rw [meetsCdhz25FloorFri,cpow,←lb,←n,←pow,←arity,←len] at h
    exact h
  have notOne : (e.get! 9).toNat ≠ 1 := fun eq => contractive (arity.symm.trans eq)
  exact ⟨⟨fresh long tag (by decide) (by decide +kernel),
    fresh long tag (by decide) (by decide +kernel),
    fresh long tag (by decide) (by decide +kernel),
    fresh long tag (by decide) (by decide +kernel),long,
    UInt8.toNat_inj.mp tag,UInt8.toNat_inj.mp zero,UInt8.toNat_inj.mp major,
    UInt8.toNat_inj.mp minor,by omega,deg,notOne,floor,flags,salt⟩,
    ⟨words,word,claim⟩,⟨k,read,key,lb,n,pow,arity,len,cpow⟩⟩

private theorem split_iff (read : decodeV7Key vk = some k) (words : Claims) (e : ByteArray) :
    (∀ z ∈ gates (input k words e), z = 0) ↔
      141 ≤ e.size ∧ Prefix k e ∧ e.extract 13 77 = k.vkDigest64.toBytes ∧
        e.extract 77 141 = v7ClaimDigest64 words := by
  rw [gates,List.forall_mem_cons,length_iff,List.forall_mem_append,List.forall_mem_append,
    and_assoc]
  apply and_congr_right
  intro long
  rw [prefix_iff (V7Key.decoded read) words e long]
  have key : (e.extract 13 77).size = 64 := by rw [ByteArray.size_extract];omega
  have claim : (e.extract 77 141).size = 64 := by rw [ByteArray.size_extract];omega
  have len : (v7ClaimDigest64 words).size = 64 := Cryptix.CertiFRI.P3.Digest64.toBytes_size _
  exact and_congr Iff.rfl
    (and_congr (digest_iff key k.vkDigest64.toBytes_size) (digest_iff claim len))

theorem guards_iff (read : decodeV7Key vk = some k)
    (word : decodeClaims claims = some words) (e : ByteArray) :
    (∀ z ∈ gates (input k words e), z = 0) ↔ Guards vk claims e := by
  rw [split_iff read]
  constructor
  · rintro ⟨long,pre,key,cl⟩
    exact as_guards read word e long pre key cl
  · rintro ⟨h,⟨w,hw,claim⟩,⟨key,hk,digest,lb,n,pow,arity,len,_⟩⟩
    rw [read] at hk
    rw [word] at hw
    cases hk
    cases hw
    obtain ⟨_,_,_,_,long,tag,zero,major,minor,_,deg,_,_,flags,salt⟩ := h
    exact ⟨long,⟨by rw [tag];rfl,by rw [zero];rfl,by rw [major];rfl,by rw [minor];rfl,
      deg,lb,n,pow,arity,len,flags,salt⟩,digest,claim⟩

/-- The exact verifier for a transparent v7 envelope has only the
raw STARK verification left once these header equations hold. -/
theorem envelope_iff (read : decodeV7Key vk = some k)
    (word : decodeClaims claims = some words) (e : ByteArray) :
    verifyV7EnvelopeBytes false vk claims e = .ok () ↔
      (∀ z ∈ gates (input k words e), z = 0) ∧
      verifyProtocolV7Bytes vk claims (body e) = true := by
  rw [V7Envelope.envelope_iff,guards_iff read word]

open Cryptix.CertiBlake2b (Digest64)

/-- A second, independent comparison for each byte is needed when
the caller also supplies the two expected header digests. -/
def withPins (pins : Pins) (claim : Digest64) (w : Wires) : List F :=
  gates w ++ digestGates w.keyBytes (image pins.embedded.toBytes) ++
    digestGates w.claimBytes (image claim.toBytes)

theorem pinned_count (pins : Pins) (claim : Digest64) (w : Wires) :
    (withPins pins claim w).length = 269 := by
  simp [withPins,count,digestGates]

theorem authorized_iff (read : decodeV7Key vk = some k)
    (word : decodeClaims claims = some words) (pins : Pins) (claim : Digest64)
    (e : ByteArray) :
    (∀ z ∈ withPins pins claim (input k words e), z = 0) ↔
      Authorized pins claim vk claims e := by
  rw [withPins,List.forall_mem_append,List.forall_mem_append,and_assoc,guards_iff read word,
    Authorized]
  apply and_congr_right
  intro h
  have size : 141 ≤ e.size := Header.long h.1
  have key : (e.extract 13 77).size = 64 := by rw [ByteArray.size_extract];omega
  have cl : (e.extract 77 141).size = 64 := by rw [ByteArray.size_extract];omega
  exact and_congr (digest_iff key pins.embedded.toBytes_size) (digest_iff cl claim.toBytes_size)

theorem transparent_iff (read : decodeV7Key vk = some k)
    (word : decodeClaims claims = some words) (pins : Pins) (claim : Digest64)
    (e : ByteArray) :
    checkTransparent pins claim vk claims e = true ↔
      (∀ z ∈ withPins pins claim (input k words e), z = 0) ∧
      verifyProtocolV7Bytes vk claims (body e) = true := by
  rw [V7Envelope.transparent_iff,authorized_iff read word]

end HeaderGates

end Ix.Cert.Akita.Binding.V7Envelope
