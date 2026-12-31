import Ix.Cert.Akita.BindingBytes

/-!
# Transparent v7 envelope and raw body

These equivalences expose the guards in the deployed transparent
verifier. The raw call consumes the exact suffix after byte 140.
The header check compares two 64-byte digest slices. The stronger
policy check also authenticates the whole key and the original
claim encoding. No additional tag is accepted by these theorems.
-/

namespace Ix.Cert.Akita.Binding.V7Envelope

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Ix.Cert.MultiStark.V7PureVerifier

def body (e : ByteArray) := e.extract 141 e.size

def parameters (e : ByteArray) : V7.V7Params where
  logBlowup := (e.get! 5).toNat
  numQueries := (e.get! 6).toNat + 256 * (e.get! 7).toNat
  commitPowBits := 0
  queryPowBits := (e.get! 8).toNat
  maxLogArity := (e.get! 9).toNat
  logFinalPolyLen := (e.get! 10).toNat
  capHeight := 0

/-- All transparent prefix checks, including the retired encodings.
The transparent branch permits both values of the low flag bit. -/
def Header (e : ByteArray) : Prop :=
  e.extract 0 9 ≠ "IXSTARK6\x00".toUTF8 ∧
  e.extract 0 8 ≠ "IXAIUR2\x00".toUTF8 ∧ e.extract 0 8 ≠ "IXAGGR2\x00".toUTF8 ∧
  e.extract 0 4 ≠ ByteArray.mk #[0xF8,0,0,6] ∧
  141 ≤ e.size ∧ e.get! 0 = 0xF9 ∧ e.get! 1 = 0 ∧ e.get! 2 = 0 ∧ e.get! 3 = 6 ∧
  (e.get! 4).toNat ≠ 3 ∧ (e.get! 4).toNat = 5 ∧ (e.get! 9).toNat ≠ 1 ∧
  V7.meetsCdhz25Floor (parameters e) = true ∧ e.get! 11 ≤ 1 ∧ (e.get! 12).toNat = 0

def ClaimBytes (claims e : ByteArray) : Prop :=
  ∃ words, decodeClaims claims = some words ∧
    e.extract 77 141 = v7ClaimDigest64 words

def KeyBytes (vk e : ByteArray) : Prop :=
  ∃ k, decodeV7Key vk = some k ∧
    e.extract 13 77 = k.vkDigest64.toBytes ∧
    (parameters e).logBlowup = k.sys.fri.logBlowup ∧
    (parameters e).numQueries = k.sys.fri.numQueries ∧
    (parameters e).queryPowBits = k.sys.fri.queryPowBits ∧
    (parameters e).maxLogArity = k.sys.fri.maxLogArity ∧
    (parameters e).logFinalPolyLen = k.sys.fri.logFinalPolyLen ∧
    k.sys.fri.commitPowBits = 0

def Guards (vk claims e : ByteArray) : Prop :=
  Header e ∧ ClaimBytes claims e ∧ KeyBytes vk e

private theorem fail_if (c : Prop) [Decidable c] (err : String) (next : Except String Unit) :
    (if c then Except.error err else next) = .ok () ↔ ¬c ∧ next = .ok () := by
  split <;> simp [*]

private theorem fail_unless (c : Prop) [Decidable c] (err : String) (next : Except String Unit) :
    (if c then next else Except.error err) = .ok () ↔ c ∧ next = .ok () := by
  split <;> simp [*]

attribute [local irreducible] verifyProtocolV7Bytes decodeV7Key decodeClaims
  v7ClaimDigest64 V7.meetsCdhz25Floor

theorem envelope_iff (vk claims e : ByteArray) :
    verifyV7EnvelopeBytes false vk claims e = .ok () ↔
      Guards vk claims e ∧ verifyProtocolV7Bytes vk claims (body e) = true := by
  cases c : decodeClaims claims <;> cases k : decodeV7Key vk <;>
    simp only [verifyV7EnvelopeBytes,Guards,Header,ClaimBytes,KeyBytes,body,parameters,
      throw,throwThe,MonadExceptOf.throw,pure,Except.pure,bind,Except.bind,
      Bool.false_eq_true,ite_false,Bool.not_false,Bool.false_and,Bool.true_and,
      c,k,fail_if,fail_unless,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
      not_or,ne_eq,Decidable.not_not,gt_iff_lt,Nat.not_lt,UInt8.not_lt,
      Option.some.injEq,reduceCtorEq,exists_eq_left',false_and,exists_false,
      and_assoc,and_false,and_true]

open Cryptix.CertiBlake2b (byteOrZero byteOrZero_eq_get)

private theorem at_byte {e : ByteArray} {i : Nat} (hi : i < e.size) :
    byteOrZero e i = e.get! i := by
  rw [byteOrZero_eq_get hi]
  cases e with
  | mk bytes => exact (getElem!_pos bytes i hi).symm

private theorem le16 (lo hi : UInt8) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat = lo.toNat + 256 * hi.toNat := by
  rw [UInt16.toNat_or,UInt16.toNat_shiftLeft,UInt8.toNat_toUInt16,UInt8.toNat_toUInt16]
  change lo.toNat ||| ((hi.toNat <<< 8) % 65536) = _
  have bound : hi.toNat <<< 8 < 65536 := by rw [Nat.shiftLeft_eq];have := hi.toNat_lt;omega
  rw [Nat.mod_eq_of_lt bound,Nat.or_comm,
    ←Nat.shiftLeft_add_eq_or_of_lt (i := 8) lo.toNat_lt,Nat.shiftLeft_eq]
  omega

theorem read_queries (e : ByteArray) (long : 141 ≤ e.size) :
    (V7.readU16LE e 6).toNat = (parameters e).numQueries := by
  unfold V7.readU16LE
  rw [at_byte (by omega),at_byte (by omega),le16]
  rfl

/-- Recover the actual typed header from the same slices that the raw
wrapper tests. In particular, the two implementations read the 16-bit
query count identically. -/
theorem decoded {e : ByteArray} (guard : Header e) {key claim : Digest64}
    (vk : e.extract 13 77 = key.toBytes) (cl : e.extract 77 141 = claim.toBytes) :
    V7.V7Header.decode e = .ok ⟨false,.fp5,parameters e,(e.get! 11 == 1),0,key,claim⟩ := by
  obtain ⟨_,_,_,_,long,b0,b1,b2,b3,_,ext,_,params,flags,salt⟩ := guard
  have zero (i : Nat) (h : i < 13) := at_byte (e := e) (i := i) (by omega)
  have fresh : V7.isLegacyIxStark7 e = false := by
    simp [V7.isLegacyIxStark7,zero 0 (by decide),b0]
  have enough : ¬e.size < V7.v7HeaderLen := Nat.not_lt.mpr long
  have deg : e.get! 4 = 5 := UInt8.toNat_inj.mp ext
  have clear : e.get! 12 = 0 := UInt8.toNat_inj.mp salt
  have getVK := (Digest64.ofBytesAt?_some_iff e 13 key).mpr ⟨by omega,vk⟩
  have getCl := (Digest64.ofBytesAt?_some_iff e 77 claim).mpr ⟨long,cl⟩
  have flag : e.get! 11 = 0 ∨ e.get! 11 = 1 := by
    have le : (e.get! 11).toNat ≤ 1 := flags
    have h : (e.get! 11).toNat = 0 ∨ (e.get! 11).toNat = 1 := by omega
    exact h.imp (fun eq => UInt8.toNat_inj.mp eq) (fun eq => UInt8.toNat_inj.mp eq)
  have count := read_queries e long
  unfold parameters at params count ⊢
  rcases flag with f|f <;>
    simp [V7.V7Header.decode,fresh,enough,zero 0 (by decide),zero 1 (by decide),
      zero 2 (by decide),zero 3 (by decide),zero 4 (by decide),zero 5 (by decide),
      zero 8 (by decide),zero 9 (by decide),zero 10 (by decide),zero 11 (by decide),
      zero 12 (by decide),b0,b1,b2,b3,deg,clear,f,count,params,getVK,getCl,
      IxVersion.current,IxVersion.MAJOR_CURRENT,IxVersion.MINOR_CURRENT,V7.flagFixedOuterShape,
      V7.ExtDegree.ofByte?,bind,Except.bind,pure,Except.pure]

theorem Header.long {e : ByteArray} (h : Header e) : 141 ≤ e.size :=
  h.2.2.2.2.1

theorem body_size (e : ByteArray) : (body e).size = e.size - 141 := by
  rw [body,ByteArray.size_extract,Nat.min_self]

private theorem slice {e : ByteArray} (i : Nat) (length : i + 64 ≤ e.size) :
    ∃ d : Digest64, e.extract i (i+64) = d.toBytes := by
  have size : (e.extract i (i+64)).size = 64 := by
    rw [ByteArray.size_extract,Nat.min_eq_left length]
    omega
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp
    ((Digest64.ofBytes?_isSome_iff _).mpr size)
  exact ⟨d,(Digest64.ofBytes?_some_iff ..).mp hd⟩

theorem Header.pins {e : ByteArray} (guard : Header e) {hdr : V7.V7Header}
    (ok : V7.V7Header.decode e = .ok hdr) :
    e.extract 13 77 = hdr.shrinkerVkDigest64.toBytes ∧
    e.extract 77 141 = hdr.claimDigest64.toBytes := by
  obtain ⟨vk,hk⟩ := slice (e := e) 13 (Nat.le_trans (by decide) guard.long)
  obtain ⟨cl,hc⟩ := slice (e := e) 77 guard.long
  rw [decoded guard hk hc] at ok
  cases ok
  exact ⟨hk,hc⟩

/-- Exact byte guards of the transparent envelope check with the two
caller-supplied digest pins. The independent full-key policy is below. -/
def Authorized (pins : Pins) (claim : Digest64) (vk claims e : ByteArray) :=
  Guards vk claims e ∧ e.extract 13 77 = pins.embedded.toBytes ∧
    e.extract 77 141 = claim.toBytes

theorem transparent_iff (pins : Pins) (claim : Digest64) (vk claims e : ByteArray) :
    checkTransparent pins claim vk claims e = true ↔
      Authorized pins claim vk claims e ∧ verifyProtocolV7Bytes vk claims (body e) = true := by
  rw [Binding.transparent_iff]
  constructor
  · rintro ⟨hdr,ok,_,key,digest,accept⟩
    obtain ⟨g,raw⟩ := (envelope_iff ..).mp accept
    obtain ⟨vkSlice,clSlice⟩ := Header.pins g.1 ok
    rw [key] at vkSlice
    rw [digest] at clSlice
    exact ⟨⟨g,vkSlice,clSlice⟩,raw⟩
  · rintro ⟨⟨g,hk,hc⟩,raw⟩
    exact ⟨_,decoded g.1 hk hc,rfl,rfl,rfl,(envelope_iff ..).mpr ⟨g,raw⟩⟩

variable {pins : Pins} {claim : Digest64} {vk claims e : ByteArray}

theorem Authorized.header (h : Authorized pins claim vk claims e) :
    V7.V7Header.decode e =
      .ok ⟨false,.fp5,parameters e,e.get! 11 == 1,0,pins.embedded,claim⟩ :=
  decoded h.1.1 h.2.1 h.2.2

/-- No gap, unconsumed suffix or extra field separates the two full
digests from the exact bytes passed to the raw verifier. -/
theorem Authorized.reassemble (h : Authorized pins claim vk claims e) :
    e.extract 0 13 ++ pins.embedded.toBytes ++ claim.toBytes ++ body e = e := by
  rw [←h.2.1,←h.2.2,body,ByteArray.extract_append_extract]
  change e.extract 0 77 ++ e.extract 77 141 ++ e.extract 141 e.size = e
  rw [ByteArray.extract_append_extract]
  change e.extract 0 141 ++ e.extract 141 e.size = e
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    ByteArray.extract_zero_max_size]

end Ix.Cert.Akita.Binding.V7Envelope
