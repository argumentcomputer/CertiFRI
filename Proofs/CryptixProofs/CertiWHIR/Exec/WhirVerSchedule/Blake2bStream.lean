import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Blake2bCodec

/-!
# `BLAKE2b-512` Block-Packing & Streaming Engine Specs (`Blake2bStream`)

Proves O(1)-composable forward-elimination Hoare specifications for the 12 `BLAKE2b-512`
block-packing and byte/word/`Ext5` streaming subroutines of `WhirVerFsm`:
- `b2PackW16` (raw `(lo, hi)` pairs with automatic `< 2^32` range-check extraction, plus
  `MemHasBlockW16` specialization), `b2PackU32`, `b2CompFF`,
- `b2StrInit`, `b2FlushBlk`, `b2PushU32`, `b2PushByte`, `b2PushBSlc`,
  `b2PushU32B`, `b2PushU32S`, `b2PushExt5`, `b2StrFin`.

Establishes exact equivalence between `WhirVerFsm`'s streaming `BLAKE2b-512` accumulator
(`B2StreamInv`) and `Blake2bDomain.hashBytes` (`Blake2b.hashWithInit`) for arbitrary
byte, `u32`, `Digest64`, and `GoldilocksExt5` payloads — including `0`-byte streams and
exact `128`-byte multiples.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Arithmetic, Block, and Byte-Stream Helper Lemmas -/

theorem gl_ofNat_succ_sub_one (n : Nat) :
    (Goldilocks.ofNat (n + 1)).sub Goldilocks.one = Goldilocks.ofNat n := by
  apply toZMod_injective
  rw [gl_toZMod_sub, toZMod_ofNat, gl_toZMod_one, toZMod_ofNat]
  push_cast; ring

theorem u32LEBytes_get! (w : Nat) {k : Nat} (hk : k < 4) :
    (u32LEBytes w).get! k = ((w / 256 ^ k) % 256).toUInt8 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [u32LEBytes, ByteArray.get!]

/-- Encode a list of 64-bit words in little-endian order (`pushWord64` fold). -/
def pushWords64 (ws : List UInt64) : ByteArray :=
  ws.foldl LittleEndian.pushWord64 ByteArray.empty

theorem pushWord64_eq_append (bs : ByteArray) (w : UInt64) :
    LittleEndian.pushWord64 bs w = bs ++ LittleEndian.pushWord64 ByteArray.empty w := by
  apply ByteArray.ext; apply Array.toList_inj.mp
  rw [ByteArray.data_append, Array.toList_append]
  unfold LittleEndian.pushWord64
  simp [ByteArray.data_push]

theorem byteArray_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.toList_inj.mp
  simp [ByteArray.data_append, Array.toList_append]

theorem pushWords64_foldl (acc : ByteArray) (ws : List UInt64) :
    ws.foldl LittleEndian.pushWord64 acc = acc ++ pushWords64 ws := by
  induction ws generalizing acc with
  | nil => simp [pushWords64]
  | cons w rest ih =>
    simp only [List.foldl_cons, pushWords64]
    rw [ih (LittleEndian.pushWord64 acc w), ih (LittleEndian.pushWord64 ByteArray.empty w),
      pushWord64_eq_append acc w, byteArray_append_assoc]

theorem pushWords64_cons (w : UInt64) (ws : List UInt64) :
    pushWords64 (w :: ws) = LittleEndian.pushWord64 ByteArray.empty w ++ pushWords64 ws := by
  simpa [pushWords64] using pushWords64_foldl (LittleEndian.pushWord64 ByteArray.empty w) ws

theorem pushWords64_append (a b : List UInt64) :
    pushWords64 (a ++ b) = pushWords64 a ++ pushWords64 b := by
  unfold pushWords64
  rw [List.foldl_append, pushWords64_foldl]; rfl

theorem pushWords64_size (ws : List UInt64) : (pushWords64 ws).size = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [pushWords64_cons, ByteArray.size_append, pushWord64_size, ih, List.length_cons]
    simp [ByteArray.size_empty]; omega

theorem word64_pushWords64_at (ws : List UInt64) (k : Nat) :
    LittleEndian.word64 (pushWords64 ws) (8 * k) = ws.getD k 0 := by
  by_cases hlt : k < ws.length
  · have hsplit : ws = ws.take k ++ ws[k]'hlt :: ws.drop (k + 1) := by
      have h1 := (List.take_append_drop k ws).symm
      rw [List.drop_eq_getElem_cons hlt] at h1
      exact h1
    conv_lhs => rw [hsplit, pushWords64_append, pushWords64_cons, ← byteArray_append_assoc,
      ← pushWord64_eq_append]
    have hsz : (pushWords64 (ws.take k)).size = 8 * k := by
      rw [pushWords64_size, List.length_take, Nat.min_eq_left (by omega)]
    rw [← hsz, word64_pushWord64_at]
    simp [List.getD, hlt]
  · have hge : (pushWords64 ws).size ≤ 8 * k := by rw [pushWords64_size]; omega
    have hget : ws.getD k 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (show ws.length ≤ k by omega)]
    rw [hget]
    unfold LittleEndian.word64
    have h0 : ∀ j < 8, LittleEndian.byteOrZero (pushWords64 ws) (8 * k + j) = 0 := fun j _ => by
      unfold LittleEndian.byteOrZero; simp [show ¬(8 * k + j < (pushWords64 ws).size) by omega]
    have hb0 := h0 0 (by omega); simp only [Nat.add_zero] at hb0
    rw [hb0, h0 1 (by omega), h0 2 (by omega), h0 3 (by omega),
      h0 4 (by omega), h0 5 (by omega), h0 6 (by omega), h0 7 (by omega)]
    decide

theorem pushDigest64_eq_pushWords64 (d : Digest64) :
    pushDigest64 ByteArray.empty d =
      pushWords64 [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7] := by
  unfold pushDigest64 pushWords64
  simp only [pushU64LE_eq_pushWord64, List.foldl_cons, List.foldl_nil]

theorem word64_pushDigest64_at (d : Digest64) {k : Nat} (hk : k < 8) :
    LittleEndian.word64 (pushDigest64 ByteArray.empty d) (8 * k) = digestWord d k := by
  rw [pushDigest64_eq_pushWords64, word64_pushWords64_at]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Build a `Blake2b.Block` from a word function `w : Nat → UInt64`. -/
def blockOfWords (w : Nat → UInt64) : Blake2b.Block :=
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7,
   w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

theorem blockWord_blockOfWords (w : Nat → UInt64) {i : Nat} (hi : i < 16) :
    blockWord (blockOfWords w) i = w i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bytesBlock_pushWords64 (ws : List UInt64) (q : Nat) :
    Blake2b.bytesBlock (pushWords64 ws) (128 * q) =
      blockOfWords (fun i => ws.getD (16 * q + i) 0) := by
  apply blake2b_block_ext_words
  intro i hi
  rw [blockWord_blockOfWords _ hi]
  have hword : blockWord (Blake2b.bytesBlock (pushWords64 ws) (128 * q)) i =
      LittleEndian.word64 (pushWords64 ws) (128 * q + 8 * i) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
           i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hword, show 128 * q + 8 * i = 8 * (16 * q + i) by omega, word64_pushWords64_at]

theorem blockOfWords_u32_eq_bytesBlock (acc : ByteArray) (off : Nat) :
    blockOfWords (fun k =>
      u64OfU32Pair (u32PrefixAt acc (off + 4 * (2 * k)) 4)
                   (u32PrefixAt acc (off + 4 * (2 * k + 1)) 4)) =
    Blake2b.bytesBlock acc off := by
  apply blake2b_block_ext_words
  intro i hi
  rw [blockWord_blockOfWords _ hi]
  have hword : blockWord (Blake2b.bytesBlock acc off) i = LittleEndian.word64 acc (off + 8 * i) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
           i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hword, word64_eq_u64OfU32Pair]
  rw [show off + 4 * (2 * i) = off + 8 * i by omega,
      show off + 4 * (2 * i + 1) = off + 8 * i + 4 by omega]

theorem bytesBlock_empty_eq_zero : Blake2b.bytesBlock ByteArray.empty 0 = Blake2b.Block.zero := by
  decide

theorem bytesBlock_of_size_zero {acc : ByteArray} (h0 : acc.size = 0) :
    Blake2b.bytesBlock acc 0 = Blake2b.Block.zero := by
  have heq : acc = ByteArray.empty := by
    apply ByteArray.ext; apply Array.ext
    · simpa using h0
    · intro i hi; exfalso; change i < acc.size at hi; omega
  rw [heq]; exact bytesBlock_empty_eq_zero

theorem blake2bDomain_hashBytes_eq (domId : Nat) (acc : ByteArray) :
    (blake2bDomainOfId domId).hashBytes acc = Blake2b.hashWithInit (blake2bDomainH0 domId) acc := rfl

theorem byteArray_extract_append_u32 {acc : ByteArray} {b : UInt8} {base : Nat}
    (hsz : base + 3 = acc.size) :
    acc.extract 0 base ++ u32LEBytes (u32PrefixAt (acc.push b) base 4) = acc.push b := by
  have hszL : (acc.extract 0 base).size = base := by rw [ByteArray.size_extract]; omega
  have hszR : (u32LEBytes (u32PrefixAt (acc.push b) base 4)).size = 4 := rfl
  have hszP : (acc.push b).size = base + 4 := by rw [ByteArray.size_push]; omega
  have hMod : ∀ m : Nat, ((m % 256).toUInt8).toNat = m % 256 := fun m => by
    change (m % 256) % 256 = m % 256; exact Nat.mod_mod _ _
  have h0 := (LittleEndian.byteOrZero (acc.push b) base).toNat_lt
  have h1 := (LittleEndian.byteOrZero (acc.push b) (base + 1)).toNat_lt
  have h2 := (LittleEndian.byteOrZero (acc.push b) (base + 2)).toNat_lt
  have h3 := (LittleEndian.byteOrZero (acc.push b) (base + 3)).toNat_lt
  apply ByteArray.ext; apply Array.ext
  · change (acc.extract 0 base ++ u32LEBytes (u32PrefixAt (acc.push b) base 4)).size = (acc.push b).size
    rw [ByteArray.size_append, hszL, hszR, hszP]
  · intro i hi1 hi2
    have hi : i < base + 4 := by change i < (acc.push b).size at hi2; omega
    change (acc.extract 0 base ++ u32LEBytes (u32PrefixAt (acc.push b) base 4)).data[i]'hi1 =
      (acc.push b).data[i]'hi2
    simp only [ByteArray.data_append]
    by_cases hlt : i < base
    · have hlt' : i < (acc.extract 0 base).data.size := by change i < (acc.extract 0 base).size; omega
      rw [Array.getElem_append_left hlt']
      change (acc.extract 0 base)[i]'hlt' = (acc.push b).data[i]'hi2
      simp only [ByteArray.getElem_extract, Nat.zero_add, ByteArray.data_push]
      rw [Array.getElem_push_lt (by change i < acc.size; omega)]
      rfl
    · have hge : (acc.extract 0 base).data.size ≤ i := by change (acc.extract 0 base).size ≤ i; omega
      rw [Array.getElem_append_right hge]
      have hsub : i - (acc.extract 0 base).data.size = i - base := by
        change i - (acc.extract 0 base).size = i - base; rw [hszL]
      have hidx : i - base = 0 ∨ i - base = 1 ∨ i - base = 2 ∨ i - base = 3 := by omega
      apply UInt8.toNat_inj.mp
      have hbz : ((acc.push b).data[i]'hi2).toNat = (LittleEndian.byteOrZero (acc.push b) i).toNat := by
        unfold LittleEndian.byteOrZero
        have hltP : i < (acc.push b).size := by omega
        simp only [hltP, ↓reduceDIte]
        rfl
      rw [hbz]
      simp only [hsub]
      rcases hidx with hd | hd | hd | hd
      · have hi_eq : i = base := by omega
        subst hi_eq
        simp only [hd, u32LEBytes, u32PrefixAt]
        change ((_ % 256).toUInt8).toNat = _; rw [hMod]; omega
      · have hi_eq : i = base + 1 := by omega
        subst hi_eq
        simp only [hd, u32LEBytes, u32PrefixAt]
        change (((_ / 256) % 256).toUInt8).toNat = _; rw [hMod]; omega
      · have hi_eq : i = base + 2 := by omega
        subst hi_eq
        simp only [hd, u32LEBytes, u32PrefixAt]
        change (((_ / 65536) % 256).toUInt8).toNat = _; rw [hMod]; omega
      · have hi_eq : i = base + 3 := by omega
        subst hi_eq
        simp only [hd, u32LEBytes, u32PrefixAt]
        change (((_ / 16777216) % 256).toUInt8).toNat = _; rw [hMod]; omega

theorem u32LEBytes_eq_push4 (w : Nat) :
    u32LEBytes w =
      (((ByteArray.empty.push (w % 256).toUInt8).push ((w / 256) % 256).toUInt8).push
        ((w / 65536) % 256).toUInt8).push ((w / 16777216) % 256).toUInt8 := by
  rfl

theorem byteArray_append_u32LEBytes_eq_pushes (acc : ByteArray) (w : Nat) :
    acc ++ u32LEBytes w =
      (((acc.push (w % 256).toUInt8).push ((w / 256) % 256).toUInt8).push
        ((w / 65536) % 256).toUInt8).push ((w / 16777216) % 256).toUInt8 := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append, Array.toList_append]
  simp [u32LEBytes, ByteArray.data_push, List.append_assoc]

theorem byteArray_push_slice_step {acc bs : ByteArray} {k : Nat} (hk : k < bs.size) :
    (acc ++ bs.extract 0 k).push (bs.get! k) = acc ++ bs.extract 0 (k + 1) := by
  have hget : bs.get! k = bs[k]'hk := by simp [ByteArray.get!, hk]; rfl
  rw [hget]
  apply ByteArray.ext; apply Array.ext
  · change ((acc ++ bs.extract 0 k).push (bs[k]'hk)).size = (acc ++ bs.extract 0 (k + 1)).size
    simp only [ByteArray.size_push, ByteArray.size_append, ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hszL : (acc.data ++ (bs.extract 0 k).data).size = acc.size + k := by
      rw [Array.size_append]; change acc.size + (bs.extract 0 k).size = acc.size + k
      rw [ByteArray.size_extract]; omega
    change ((acc ++ bs.extract 0 k).push (bs[k]'hk)).data[i]'hi1 =
      (acc ++ bs.extract 0 (k + 1)).data[i]'hi2
    simp only [ByteArray.data_push, ByteArray.data_append]
    by_cases hilt : i < acc.size
    · have hilt1 : i < (acc.data ++ (bs.extract 0 k).data).size := by omega
      rw [Array.getElem_push_lt hilt1, Array.getElem_append_left hilt, Array.getElem_append_left hilt]
    · by_cases hik : i < acc.size + k
      · have hilt1 : i < (acc.data ++ (bs.extract 0 k).data).size := by omega
        rw [Array.getElem_push_lt hilt1, Array.getElem_append_right (by change acc.size ≤ i; omega),
          Array.getElem_append_right (by change acc.size ≤ i; omega)]
        change (bs.extract 0 k)[i - acc.size]'(by rw [ByteArray.size_extract]; omega) =
          (bs.extract 0 (k + 1))[i - acc.size]'(by rw [ByteArray.size_extract]; omega)
        simp only [ByteArray.getElem_extract, Nat.zero_add]
      · have hieq : i = (acc.data ++ (bs.extract 0 k).data).size := by
          have : i < (acc ++ bs.extract 0 (k + 1)).size := hi2
          rw [ByteArray.size_append, ByteArray.size_extract] at this
          omega
        simp only [hieq, Array.getElem_push_eq]
        have hge : acc.data.size ≤ (acc.data ++ (bs.extract 0 k).data).size := by
          change acc.size ≤ _; omega
        rw [Array.getElem_append_right hge]
        have hsub : (acc.data ++ (bs.extract 0 k).data).size - acc.data.size = k := by
          change (acc.data ++ (bs.extract 0 k).data).size - acc.size = k; omega
        change bs[k]'hk = (bs.extract 0 (k + 1))[(acc.data ++ (bs.extract 0 k).data).size - acc.data.size]'(by
          rw [ByteArray.size_extract]; omega)
        simp only [ByteArray.getElem_extract, Nat.zero_add, hsub]

theorem byteArray_append_u32_step {acc bs : ByteArray} {k : Nat}
    (hk : 4 * k + 4 ≤ bs.size) :
    acc ++ bs.extract 0 (4 * k) ++ u32LEBytes (readU32LEAt bs k) =
      acc ++ bs.extract 0 (4 * (k + 1)) := by
  have hMod : ∀ (b : UInt8), (b.toNat % 256).toUInt8 = b := fun b => by
    apply UInt8.toNat_inj.mp
    change (b.toNat % 256) % 256 = b.toNat
    rw [Nat.mod_eq_of_lt b.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]
  have hr : readU32LEAt bs k =
      (bs.get! (4 * k)).toNat + 256 * (bs.get! (4 * k + 1)).toNat +
      65536 * (bs.get! (4 * k + 2)).toNat + 16777216 * (bs.get! (4 * k + 3)).toNat := by
    unfold readU32LEAt; simp [hk]
  have h0 := (bs.get! (4 * k)).toNat_lt
  have h1 := (bs.get! (4 * k + 1)).toNat_lt
  have h2 := (bs.get! (4 * k + 2)).toNat_lt
  have h3 := (bs.get! (4 * k + 3)).toNat_lt
  rw [byteArray_append_u32LEBytes_eq_pushes, hr]
  rw [show ((bs.get! (4 * k)).toNat + 256 * (bs.get! (4 * k + 1)).toNat +
        65536 * (bs.get! (4 * k + 2)).toNat + 16777216 * (bs.get! (4 * k + 3)).toNat) % 256 =
        (bs.get! (4 * k)).toNat % 256 by omega, hMod,
      show (((bs.get! (4 * k)).toNat + 256 * (bs.get! (4 * k + 1)).toNat +
        65536 * (bs.get! (4 * k + 2)).toNat + 16777216 * (bs.get! (4 * k + 3)).toNat) / 256) % 256 =
        (bs.get! (4 * k + 1)).toNat % 256 by omega, hMod,
      show (((bs.get! (4 * k)).toNat + 256 * (bs.get! (4 * k + 1)).toNat +
        65536 * (bs.get! (4 * k + 2)).toNat + 16777216 * (bs.get! (4 * k + 3)).toNat) / 65536) % 256 =
        (bs.get! (4 * k + 2)).toNat % 256 by omega, hMod,
      show (((bs.get! (4 * k)).toNat + 256 * (bs.get! (4 * k + 1)).toNat +
        65536 * (bs.get! (4 * k + 2)).toNat + 16777216 * (bs.get! (4 * k + 3)).toNat) / 16777216) % 256 =
        (bs.get! (4 * k + 3)).toNat % 256 by omega, hMod]
  rw [byteArray_push_slice_step (by omega), byteArray_push_slice_step (by omega),
      byteArray_push_slice_step (by omega), byteArray_push_slice_step (by omega)]
  rw [show 4 * k + 1 + 1 + 1 + 1 = 4 * (k + 1) by omega]

theorem pushWord64_eq_append_u32Pair (acc : ByteArray) (w : UInt64) :
    LittleEndian.pushWord64 acc w =
      acc ++ u32LEBytes (w.toNat % 2 ^ 32) ++ u32LEBytes (w.toNat / 2 ^ 32) := by
  rw [byteArray_append_u32LEBytes_eq_pushes, byteArray_append_u32LEBytes_eq_pushes]
  unfold LittleEndian.pushWord64
  have hbyte : ∀ k < 8, (w >>> (8 * k).toUInt64).toUInt8 = ((w.toNat / 2 ^ (8 * k)) % 256).toUInt8 := by
    intro k hk
    apply UInt8.toNat_inj.mp
    have hshr : (w >>> (8 * k).toUInt64).toNat = w.toNat / 2 ^ (8 * k) := by
      rw [UInt64.toNat_shiftRight, nat_toUInt64_toNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    change (w >>> (8 * k).toUInt64).toNat % 256 = (w.toNat / 2 ^ (8 * k) % 256) % 256
    rw [hshr, Nat.mod_mod]
  have hlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hb0 : w.toUInt8 = ((w.toNat % 2 ^ 32) % 256).toUInt8 := by
    have h := hbyte 0 (by omega); simpa [Nat.mod_mod_of_dvd] using h
  have hb1 : (w >>> 8).toUInt8 = (((w.toNat % 2 ^ 32) / 256) % 256).toUInt8 := by
    have h := hbyte 1 (by omega)
    change (w >>> 8).toUInt8 = ((w.toNat / 256) % 256).toUInt8 at h
    rw [h]; congr 1; omega
  have hb2 : (w >>> 16).toUInt8 = (((w.toNat % 2 ^ 32) / 65536) % 256).toUInt8 := by
    have h := hbyte 2 (by omega)
    change (w >>> 16).toUInt8 = ((w.toNat / 65536) % 256).toUInt8 at h
    rw [h]; congr 1; omega
  have hb3 : (w >>> 24).toUInt8 = (((w.toNat % 2 ^ 32) / 16777216) % 256).toUInt8 := by
    have h := hbyte 3 (by omega)
    change (w >>> 24).toUInt8 = ((w.toNat / 16777216) % 256).toUInt8 at h
    rw [h]; congr 1; omega
  have hb4 : (w >>> 32).toUInt8 = ((w.toNat / 2 ^ 32) % 256).toUInt8 := by
    have h := hbyte 4 (by omega)
    change (w >>> 32).toUInt8 = ((w.toNat / 2 ^ 32) % 256).toUInt8 at h
    exact h
  have hb5 : (w >>> 40).toUInt8 = (((w.toNat / 2 ^ 32) / 256) % 256).toUInt8 := by
    have h := hbyte 5 (by omega)
    change (w >>> 40).toUInt8 = ((w.toNat / (2 ^ 32 * 256)) % 256).toUInt8 at h
    rw [h, ← Nat.div_div_eq_div_mul]
  have hb6 : (w >>> 48).toUInt8 = (((w.toNat / 2 ^ 32) / 65536) % 256).toUInt8 := by
    have h := hbyte 6 (by omega)
    change (w >>> 48).toUInt8 = ((w.toNat / (2 ^ 32 * 65536)) % 256).toUInt8 at h
    rw [h, ← Nat.div_div_eq_div_mul]
  have hb7 : (w >>> 56).toUInt8 = (((w.toNat / 2 ^ 32) / 16777216) % 256).toUInt8 := by
    have h := hbyte 7 (by omega)
    change (w >>> 56).toUInt8 = ((w.toNat / (2 ^ 32 * 16777216)) % 256).toUInt8 at h
    rw [h, ← Nat.div_div_eq_div_mul]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

theorem pushBytes_base_eq_append_u32Pair (acc : ByteArray) (v : Goldilocks) :
    v.pushBytes acc =
      acc ++ u32LEBytes (v.toNat % 2 ^ 32) ++ u32LEBytes (v.toNat / 2 ^ 32) :=
  pushWord64_eq_append_u32Pair acc v.val

/-- Convert `MemHasDigestU32` into `MemHasU32Bytes` for `pushDigest64 ByteArray.empty d`. -/
theorem memHasDigestU32_to_u32Bytes {mem : Nat → GoldilocksExt5} {addr : Nat} {d : Digest64}
    (h : MemHasDigestU32 mem addr d) :
    MemHasU32Bytes mem addr (pushDigest64 ByteArray.empty d) := by
  have hsz : (pushDigest64 ByteArray.empty d).size = 64 := by rw [pushDigest64_size]; rfl
  refine ⟨by rw [hsz], fun i hi => ?_⟩
  rw [hsz] at hi
  have hi16 : i < 16 := by omega
  rw [h i hi16]
  apply congrArg GoldilocksExt5.embed
  have hlt : 4 * i + 4 ≤ (pushDigest64 ByteArray.empty d).size := by rw [hsz]; omega
  rw [readU32LEAt_eq_u32PrefixAt hlt]
  have hwd : LittleEndian.word64 (pushDigest64 ByteArray.empty d) (8 * (i / 2)) =
      digestWord d (i / 2) := word64_pushDigest64_at d (by omega)
  rw [word64_eq_u64OfU32Pair] at hwd
  have hlo : u32PrefixAt (pushDigest64 ByteArray.empty d) (8 * (i / 2)) 4 < 2 ^ 32 :=
    u32PrefixAt_lt _ _ 4 (le_refl _)
  have hhi : u32PrefixAt (pushDigest64 ByteArray.empty d) (8 * (i / 2) + 4) 4 < 2 ^ 32 :=
    u32PrefixAt_lt _ _ 4 (le_refl _)
  have hnat := congrArg UInt64.toNat hwd
  rw [u64OfU32Pair_toNat hlo hhi] at hnat
  unfold digest64U32Limb; dsimp only
  rw [digest64Words_getD_eq _ (by omega)]
  by_cases heven : i % 2 = 0
  · simp only [heven, beq_self_eq_true, ↓reduceIte]
    have h4i : 4 * i = 8 * (i / 2) := by omega
    rw [h4i, show (digestWord d (i / 2)).toNat % 2 ^ 32 =
      u32PrefixAt (pushDigest64 ByteArray.empty d) (8 * (i / 2)) 4 by omega]
  · have hodd : i % 2 = 1 := by omega
    simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have h4i : 4 * i = 8 * (i / 2) + 4 := by omega
    rw [h4i, show (digestWord d (i / 2)).toNat / 2 ^ 32 =
      u32PrefixAt (pushDigest64 ByteArray.empty d) (8 * (i / 2) + 4) 4 by omega]

/-- Concatenate two adjacent `MemHasU32Bytes` slices. -/
theorem memHasU32Bytes_append {mem : Nat → GoldilocksExt5} {addr : Nat} {a b : ByteArray}
    (ha : MemHasU32Bytes mem addr a)
    (hb : MemHasU32Bytes mem (addr + a.size / 4) b) :
    MemHasU32Bytes mem addr (a ++ b) := by
  rcases ha with ⟨haMod, haAt⟩
  rcases hb with ⟨hbMod, hbAt⟩
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  refine ⟨by rw [hsz]; omega, fun i hi => ?_⟩
  rw [hsz] at hi
  by_cases hlt : i < a.size / 4
  · rw [haAt i hlt]
    apply congrArg GoldilocksExt5.embed
    rw [readU32LEAt_eq_u32PrefixAt (by omega), readU32LEAt_eq_u32PrefixAt (by rw [hsz]; omega),
      u32PrefixAt_append_left (le_refl _) (by omega)]
  · have hj : i - a.size / 4 < b.size / 4 := by omega
    have h := hbAt (i - a.size / 4) hj
    rw [show addr + a.size / 4 + (i - a.size / 4) = addr + i by omega] at h
    rw [h]
    apply congrArg GoldilocksExt5.embed
    rw [readU32LEAt_eq_u32PrefixAt (by omega), readU32LEAt_eq_u32PrefixAt (by rw [hsz]; omega)]
    unfold u32PrefixAt
    rw [byteOrZero_append_right (by omega), byteOrZero_append_right (by omega),
      byteOrZero_append_right (by omega), byteOrZero_append_right (by omega)]
    rw [show 4 * i - a.size = 4 * (i - a.size / 4) by omega,
      show 4 * i + 1 - a.size = 4 * (i - a.size / 4) + 1 by omega,
      show 4 * i + 2 - a.size = 4 * (i - a.size / 4) + 2 by omega,
      show 4 * i + 3 - a.size = 4 * (i - a.size / 4) + 3 by omega]

/-- Fold-pushing an `Array GoldilocksExt5` onto `acc`, defined via `Nat.rec` on prefix length
so stepping `k → k + 1` is O(1) `rfl`. -/
def pushExt5Prefix (xs : Array GoldilocksExt5) (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | k + 1 =>
    let prev := pushExt5Prefix xs acc k
    if hk : k < xs.size then (xs[k]'hk).pushBytes prev else prev

theorem pushExt5Prefix_size (xs : Array GoldilocksExt5) (acc : ByteArray) :
    ∀ k ≤ xs.size, (pushExt5Prefix xs acc k).size = acc.size + 40 * k
  | 0, _ => by simp [pushExt5Prefix]
  | k + 1, hk => by
    have hk' : k < xs.size := by omega
    simp only [pushExt5Prefix, hk', ↓reduceDIte, pushBytes_ext5_size]
    rw [pushExt5Prefix_size xs acc k (by omega)]; omega

theorem pushExt5Prefix_eq_foldl (xs : Array GoldilocksExt5) (acc : ByteArray) :
    pushExt5Prefix xs acc xs.size = xs.foldl (fun buf x => x.pushBytes buf) acc := by
  have hgen : ∀ (l : List GoldilocksExt5) (init : ByteArray),
      pushExt5Prefix ⟨l⟩ init l.length = l.foldl (fun buf x => x.pushBytes buf) init := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro init; rfl
    | append_singleton l x ih =>
      intro init
      have hlen : (l ++ [x]).length = l.length + 1 := by simp
      rw [hlen]
      simp only [pushExt5Prefix, show l.length < (Array.mk (l ++ [x])).size by simp, ↓reduceDIte]
      have hpre : pushExt5Prefix ⟨l ++ [x]⟩ init l.length = pushExt5Prefix ⟨l⟩ init l.length := by
        have hgo : ∀ k ≤ l.length, pushExt5Prefix ⟨l ++ [x]⟩ init k = pushExt5Prefix ⟨l⟩ init k := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            have hm1 : m < (Array.mk (l ++ [x])).size := by
              change m < (l ++ [x]).length; rw [List.length_append, List.length_singleton]; omega
            have hm2 : m < (Array.mk l).size := by change m < l.length; omega
            simp only [pushExt5Prefix, hm1, hm2, ↓reduceDIte, ihm (by omega)]
            have helem : (Array.mk (l ++ [x]))[m]'hm1 = (Array.mk l)[m]'hm2 := by
              change (l ++ [x])[m]'(by rw [List.length_append, List.length_singleton]; omega) = l[m]'hm2
              exact List.getElem_append_left (by omega)
            rw [helem]
        exact hgo l.length (le_refl _)
      rw [hpre, ih init, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hlast : (Array.mk (l ++ [x]))[l.length]'(by simp) = x := by
        change (l ++ [x])[l.length]'(by simp) = x
        simp
      rw [hlast]
  rcases xs with ⟨l⟩
  rw [show (Array.mk l).size = l.length from rfl, hgen l acc]
  exact Array.foldl_toList _

/-! ## 2. Block-Packing Subroutines (`b2PackW16`, `b2PackU32`, `b2CompFF`) -/

section PackSubs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Single 4-instruction `opChPackU32Pair` block inside `emitSubB2PackW16`. -/
private theorem elim_packW16_pair {pcs : SubPc} {fuel p h : Nat} {s : FsmState}
    {lo0 hi0 lo1 hi1 : Goldilocks}
    (hsub : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hp : p < 8)
    (hst : s.st = pcs.b2PackW16 + (5 + 4 * p))
    (ha0 : s.a0 = Goldilocks.ofNat (8 * h + p))
    (hh_lt : 8 * h + 8 < Goldilocks.order)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hw0 : s.mem (H4MemLayout.b2BlkW + 2 * p) =
      ⟨lo0, hi0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hw1 : s.mem (H4MemLayout.b2BlkW + 2 * p + 1) =
      ⟨lo1, hi1, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    lo0.toNat < 2 ^ 32 ∧ hi0.toNat < 2 ^ 32 ∧
    lo1.toNat < 2 ^ 32 ∧ hi1.toNat < 2 ^ 32 ∧
    tape.packTable (8 * h + p) =
      (u64OfU32Pair lo0.toNat hi0.toNat, u64OfU32Pair lo1.toNat hi1.toNat) ∧
    ∃ f', f' < fuel ∧
      runWhirVerFsmFuel table pubIo memSize tape f'
        { s with
          step := s.step + 4, st := pcs.b2PackW16 + (5 + 4 * (p + 1)),
          a0 := Goldilocks.ofNat (8 * h + (p + 1)),
          e := ⟨lo0, hi0, lo1, hi1, Goldilocks.zero⟩ } = some true := by
  have h4 :
      table[pcs.b2PackW16 + (5 + 4 * p)]? =
        some (PhaseEntry.ofNat opMLoadE (H4MemLayout.b2BlkW + 2 * p + 1) 0 0 (pcs.b2PackW16 + (5 + 4 * p + 1))) ∧
      table[pcs.b2PackW16 + (5 + 4 * p + 1)]? =
        some (PhaseEntry.ofNat opMMulMem H4MemLayout.constExtX2 0 0 (pcs.b2PackW16 + (5 + 4 * p + 2))) ∧
      table[pcs.b2PackW16 + (5 + 4 * p + 2)]? =
        some (PhaseEntry.ofNat opMLinMem (H4MemLayout.b2BlkW + 2 * p) 0 1 (pcs.b2PackW16 + (5 + 4 * p + 3))) ∧
      table[pcs.b2PackW16 + (5 + 4 * p + 3)]? =
        some (PhaseEntry.ofNat opChPackU32Pair 0 0 0 (pcs.b2PackW16 + (5 + 4 * (p + 1)))) := by
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by ps_at hsub, 5, by ps_at hsub, 6, by ps_at hsub, 7, by ps_at hsub, 8⟩
    · exact ⟨by ps_at hsub, 9, by ps_at hsub, 10, by ps_at hsub, 11, by ps_at hsub, 12⟩
    · exact ⟨by ps_at hsub, 13, by ps_at hsub, 14, by ps_at hsub, 15, by ps_at hsub, 16⟩
    · exact ⟨by ps_at hsub, 17, by ps_at hsub, 18, by ps_at hsub, 19, by ps_at hsub, 20⟩
    · exact ⟨by ps_at hsub, 21, by ps_at hsub, 22, by ps_at hsub, 23, by ps_at hsub, 24⟩
    · exact ⟨by ps_at hsub, 25, by ps_at hsub, 26, by ps_at hsub, 27, by ps_at hsub, 28⟩
    · exact ⟨by ps_at hsub, 29, by ps_at hsub, 30, by ps_at hsub, 31, by ps_at hsub, 32⟩
    · exact ⟨by ps_at hsub, 33, by ps_at hsub, 34, by ps_at hsub, 35, by ps_at hsub, 36⟩
  rcases h4 with ⟨hp0, hp1, hp2, hp3⟩
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; exact hp0)
    (gl_lt_order_of_le_65536 (by unfold H4MemLayout.b2BlkW; omega)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_mulMem_abs hp1 (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_addMem_abs hp2
    (gl_lt_order_of_le_65536 (by unfold H4MemLayout.b2BlkW; omega)) hr2
  dsimp only at hr3
  have he3 : ((s.mem (H4MemLayout.b2BlkW + 2 * p + 1)).mul (s.mem H4MemLayout.constExtX2)).add
      (s.mem (H4MemLayout.b2BlkW + 2 * p)) = ⟨lo0, hi0, lo1, hi1, Goldilocks.zero⟩ := by
    rw [hw1, hx2, hw0, ext5_u32Pair_mul_X2, ext5_pack_pair_add]
  rw [he3] at hr3
  obtain ⟨hc0, hc1, hc2, hc3, hpt, f4, hf4, hr4⟩ := elim_packU32Pair hp3 hr3
  dsimp only at hc0 hc1 hc2 hc3 hpt hr4
  rw [ha0, gl_toNat_ofNat_lt (by omega)] at hpt
  rw [ha0, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
    show 8 * h + p + 1 = 8 * h + (p + 1) by omega,
    show s.step + 1 + 1 + 1 + 1 = s.step + 4 by omega] at hr4
  exact ⟨hc0, hc1, hc2, hc3, hpt, f4, by omega, hr4⟩

/-- `sub_b2_pack_w16` on raw `(lo, hi, 0, 0, 0)` words: enforces `lo, hi < 2^32` on ALL 16 words,
allocates `b2HCur = h` (`b2NextH += 26`), and packs `packTableBlock tape.packTable h = blk`! -/
theorem sub_b2PackW16_raw_spec {pcs : SubPc} {fuel retSt : Nat} {s : FsmState}
    {ws : Nat → Goldilocks × Goldilocks}
    (hsub : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PackW16)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hws : ∀ i < 16, s.mem (H4MemLayout.b2BlkW + i) =
      ⟨(ws i).1, (ws i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (h : Nat) (blk : Blake2b.Block) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h < 2 ^ 60 ∧
      (s.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat h ∧
      s'.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
      B2NextHOk s' ∧
      (∀ i < 16, (ws i).1.toNat < 2 ^ 32 ∧ (ws i).2.toNat < 2 ^ 32 ∧
        blockWord blk i = u64OfU32Pair (ws i).1.toNat (ws i).2.toNat) ∧
      packTableBlock tape.packTable h = blk ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2NextH) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hnext with ⟨h, hh, hbd⟩
  have hh_lt : 8 * h + 8 < Goldilocks.order := by unfold Goldilocks.order; omega
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeA0_abs (by ps_at hsub, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at hsub, 2)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 3)
    (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨f5, hf5, hr5⟩ := elim_regLin_a0 (by ps_at hsub, 4) hr4
  dsimp only at hr5
  have hmem_hcur : (memWrite (memWrite s.mem H4MemLayout.b2HCur
      (GoldilocksExt5.embed ((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0))))
      H4MemLayout.b2NextH
      (GoldilocksExt5.embed (((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0)).add (Goldilocks.ofNat 26)))
      H4MemLayout.b2HCur).c0 = Goldilocks.ofNat h := by
    rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hh, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
  have ha0_5 :
      ((memWrite (memWrite s.mem H4MemLayout.b2HCur
          (GoldilocksExt5.embed ((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0))))
          H4MemLayout.b2NextH
          (GoldilocksExt5.embed (((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0)).add (Goldilocks.ofNat 26)))
          H4MemLayout.b2HCur).c0.add (Goldilocks.ofNat 0)).add
      ((Goldilocks.ofNat 7).mul
        (memWrite (memWrite s.mem H4MemLayout.b2HCur
          (GoldilocksExt5.embed ((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0))))
          H4MemLayout.b2NextH
          (GoldilocksExt5.embed (((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0)).add (Goldilocks.ofNat 26)))
          H4MemLayout.b2HCur).c0) = Goldilocks.ofNat (8 * h + 0) := by
    rw [hmem_hcur, gl_regLin_scale_self]; rw [show (7 + 1) * h = 8 * h + 0 by omega]
  set m5 := memWrite (memWrite s.mem H4MemLayout.b2HCur
      (GoldilocksExt5.embed ((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0))))
      H4MemLayout.b2NextH
      (GoldilocksExt5.embed (((s.mem H4MemLayout.b2NextH).c0.add (Goldilocks.ofNat 0)).add (Goldilocks.ofNat 26)))
  have hx2_5 : m5 H4MemLayout.constExtX2 = constExtX2Val := by
    dsimp only [m5]; rw [mw_ne (by decide), mw_ne (by decide), hx2]
  have hws5 : ∀ i < 16, m5 (H4MemLayout.b2BlkW + i) =
      ⟨(ws i).1, (ws i).2, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := fun i hi => by
    dsimp only [m5]
    rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.b2NextH; omega),
      mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.b2HCur; omega), hws i hi]
  -- Eliminate the 8 pairs via `elim_packW16_pair`:
  have hpair_go : ∀ (p : Nat) (hp : p ≤ 8) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2PackW16 + (5 + 4 * p) →
      st0.a0 = Goldilocks.ofNat (8 * h + p) →
      st0.mem = m5 →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      (∀ k, p ≤ k → k < 8 →
        (ws (2 * k)).1.toNat < 2 ^ 32 ∧ (ws (2 * k)).2.toNat < 2 ^ 32 ∧
        (ws (2 * k + 1)).1.toNat < 2 ^ 32 ∧ (ws (2 * k + 1)).2.toNat < 2 ^ 32 ∧
        tape.packTable (8 * h + k) =
          (u64OfU32Pair (ws (2 * k)).1.toNat (ws (2 * k)).2.toNat,
           u64OfU32Pair (ws (2 * k + 1)).1.toNat (ws (2 * k + 1)).2.toNat)) ∧
      ∃ f' s', f' ≤ f ∧ st0.step ≤ s'.step ∧ s'.st = pcs.b2PackW16 + 37 ∧ s'.mem = m5 ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro p hp
    -- Induct on `rem = 8 - p`
    have hgo : ∀ (rem : Nat) (hrem : rem ≤ 8) {f : Nat} {st0 : FsmState},
        st0.st = pcs.b2PackW16 + (5 + 4 * (8 - rem)) →
        st0.a0 = Goldilocks.ofNat (8 * h + (8 - rem)) →
        st0.mem = m5 →
        runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
        (∀ k, 8 - rem ≤ k → k < 8 →
          (ws (2 * k)).1.toNat < 2 ^ 32 ∧ (ws (2 * k)).2.toNat < 2 ^ 32 ∧
          (ws (2 * k + 1)).1.toNat < 2 ^ 32 ∧ (ws (2 * k + 1)).2.toNat < 2 ^ 32 ∧
          tape.packTable (8 * h + k) =
            (u64OfU32Pair (ws (2 * k)).1.toNat (ws (2 * k)).2.toNat,
             u64OfU32Pair (ws (2 * k + 1)).1.toNat (ws (2 * k + 1)).2.toNat)) ∧
        ∃ f' s', f' ≤ f ∧ st0.step ≤ s'.step ∧ s'.st = pcs.b2PackW16 + 37 ∧ s'.mem = m5 ∧
          runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
      intro rem
      induction rem with
      | zero =>
        intro _ f st0 hst0 _ hm0 hr
        exact ⟨fun k h1 h2 => by omega, f, st0, le_refl _, le_refl _, hst0, hm0, hr⟩
      | succ r ih =>
        intro hrle f st0 hst0 ha0' hm0 hr
        set p0 : Nat := 8 - (r + 1)
        obtain ⟨hl0, hh0', hl1, hh1', hpt0, fp, hfp, hrp⟩ :=
          elim_packW16_pair hsub (p := p0) (by omega) hst0 ha0' hh_lt (by rw [hm0]; exact hx2_5)
            (by rw [hm0]; exact hws5 (2 * p0) (by omega))
            (by rw [hm0, show H4MemLayout.b2BlkW + 2 * p0 + 1 = H4MemLayout.b2BlkW + (2 * p0 + 1) by omega]; exact hws5 (2 * p0 + 1) (by omega))
            hr
        obtain ⟨hrest, fF, sF, hfF, hstF_step, hstF, hmF, hrF⟩ :=
          ih (by omega) (by dsimp only; rw [show p0 + 1 = 8 - r by omega])
            (by dsimp only; rw [show p0 + 1 = 8 - r by omega]) (by dsimp only; exact hm0) hrp
        refine ⟨fun k hk1 hk2 => ?_, fF, sF, by omega, by dsimp only at hstF_step; omega, hstF, hmF, hrF⟩
        by_cases hkeq : k = p0
        · rw [hkeq]; exact ⟨hl0, hh0', hl1, hh1', hpt0⟩
        · exact hrest k (by omega) hk2
    intro f st0
    have hres := hgo (8 - p) (by omega) (f := f) (st0 := st0)
    simpa [Nat.sub_sub_self hp] using hres
  obtain ⟨hpairs, f6, s6, hf6, hstep6, hst6, hm6, hr6⟩ :=
    hpair_go 0 (by omega) rfl (by dsimp only; exact ha0_5) rfl hr5
  obtain ⟨_, f7, hf7, hr7⟩ := elim_ret
    (by rw [hst6]; ps_at hsub, 37)
    (by rw [hst6]; ps_at hsub, 38)
    (gl_lt_order_of_le_65536 (by decide)) hr6
  have hstep_lt : s.step < s6.step + 2 := by dsimp only at hstep6; omega
  have hs7_lt : s6.step + 2 < 2 ^ 24 := step_lt_2p24_of_accept hr7
  set blk : Blake2b.Block := blockOfWords (fun i => u64OfU32Pair (ws i).1.toNat (ws i).2.toNat)
  have hpack : packTableBlock tape.packTable h = blk := by
    apply blake2b_block_ext_words
    intro i hi
    rw [blockWord_blockOfWords _ hi]
    have hp := (hpairs (i / 2) (by omega) (by omega)).2.2.2.2
    have h0 := (hpairs 0 (by omega) (by omega)).2.2.2.2
    have h1 := (hpairs 1 (by omega) (by omega)).2.2.2.2
    have h2 := (hpairs 2 (by omega) (by omega)).2.2.2.2
    have h3 := (hpairs 3 (by omega) (by omega)).2.2.2.2
    have h4 := (hpairs 4 (by omega) (by omega)).2.2.2.2
    have h5 := (hpairs 5 (by omega) (by omega)).2.2.2.2
    have h6 := (hpairs 6 (by omega) (by omega)).2.2.2.2
    have h7 := (hpairs 7 (by omega) (by omega)).2.2.2.2
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
           i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [packTableBlock, blockWord, h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨h, blk, f7, _, by omega, ?_, ?_, by omega, hh, ?_, ?_, ?_, hpack, ?_, hr7⟩
  · dsimp only; exact hstep_lt
  · dsimp only; rw [hm6]; dsimp only [m5]
    rw [mw_ne (by decide), mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · dsimp only; rw [hm6]; dsimp only [m5]
    rw [mw_ne (by decide), mw_eq, hh, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
  · refine ⟨h + 26, ?_, by dsimp only; omega⟩
    dsimp only; rw [hm6]; dsimp only [m5, GoldilocksExt5.embed]
    rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hh, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_add]
  · intro i hi
    have hp := hpairs (i / 2) (by omega) (by omega)
    rw [blockWord_blockOfWords _ hi]
    by_cases hev : i % 2 = 0
    · rw [show i = 2 * (i / 2) by omega]; exact ⟨hp.1, hp.2.1, rfl⟩
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact ⟨hp.2.2.1, hp.2.2.2.1, rfl⟩
  · intro a ha
    dsimp only; rw [hm6]; dsimp only [m5]
    rw [mw_ne ha.2, mw_ne ha.1]

/-- `sub_b2_pack_w16` specialized to `MemHasBlockW16 s.mem b2BlkW blk`. -/
theorem sub_b2PackW16_spec {pcs : SubPc} {fuel retSt : Nat} {blk : Blake2b.Block} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PackW16)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hblk : MemHasBlockW16 s.mem H4MemLayout.b2BlkW blk)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (h : Nat) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h < 2 ^ 60 ∧
      s'.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
      B2NextHOk s' ∧
      packTableBlock tape.packTable h = blk ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2NextH) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  let ws : Nat → Goldilocks × Goldilocks := fun i =>
    (Goldilocks.ofNat ((blockWord blk i).toNat % 2 ^ 32),
     Goldilocks.ofNat ((blockWord blk i).toNat / 2 ^ 32))
  obtain ⟨h, blk', f', s', hf', hstep', hst', hlt, _, hhcur, hnext', hws', hpack, hkept, hr'⟩ :=
    sub_b2PackW16_raw_spec (ws := ws) hsub hst hx2 hnext (fun i hi => hblk i hi) hra hret hrun
  have hblkEq : blk' = blk := by
    apply blake2b_block_ext_words
    intro i hi
    rw [(hws' i hi).2.2]
    have hlt64 : (blockWord blk i).toNat < 2 ^ 64 := (blockWord blk i).toBitVec.isLt
    dsimp only [ws]
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
        gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
        u64_reassemble_u32]
  rw [hblkEq] at hpack
  exact ⟨h, f', s', hf', hstep', hst', hlt, hhcur, hnext', hpack, hkept, hr'⟩

/-- `sub_b2_pack_u32`: packs 32 `< 2^32` `u32` words in `b2U32Buf[0..31]` into `b2BlkW[0..15]`
and tail-calls `b2PackW16`, returning via `raL2`. -/
theorem sub_b2PackU32_spec {pcs : SubPc} {fuel retSt : Nat} {u : Nat → Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PackU32)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hu_lt : ∀ j < 32, u j < 2 ^ 32)
    (hu : ∀ j < 32, s.mem (H4MemLayout.b2U32Buf + j) = GoldilocksExt5.embed (Goldilocks.ofNat (u j)))
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsPack : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let blk := blockOfWords (fun k => u64OfU32Pair (u (2 * k)) (u (2 * k + 1)))
    ∃ (h : Nat) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h < 2 ^ 60 ∧
      s'.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
      B2NextHOk s' ∧
      packTableBlock tape.packTable h = blk ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2NextH ∧
        ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro blk
  obtain ⟨f1, hf1, hr1⟩ := elim_setA0 (by rw [hst]; ps_at hsub, 0) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movIdx (by ps_at hsub, 1) hr1
  dsimp only at hr2
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 16) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2PackU32 + 2 →
      st0.idx = Goldilocks.ofNat (16 - rem) →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      (∀ j < 32, st0.mem (H4MemLayout.b2U32Buf + j) = GoldilocksExt5.embed (Goldilocks.ofNat (u j))) →
      (∀ k < 16 - rem, st0.mem (H4MemLayout.b2BlkW + k) = ext5OfU64W (blockWord blk k)) →
      (st0.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ (h : Nat) (f' : Nat) (s' : FsmState),
        f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        h < 2 ^ 60 ∧
        s'.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
        B2NextHOk s' ∧
        packTableBlock tape.packTable h = blk ∧
        MemKept st0.mem s'.mem (fun a => a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2NextH ∧
          ¬(H4MemLayout.b2BlkW + (16 - rem) ≤ a ∧ a < H4MemLayout.b2BlkW + 16)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 hidx0 _ hx2_0 hnext0 _ hblk0 hra0 hr
      obtain ⟨f3, hf3, hr3⟩ := elim_copyReg
        (by rw [hst0]; ps_at hsub, 2) (by rw [hst0]; ps_at hsub, 3) (Or.inl rfl) hr
      rw [fsmRegSel_idx] at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 4) hpcsPack hidx0 hr3
      dsimp only at hr4
      let s4 : FsmState := { st0 with step := st0.step + 2 + 1, st := pcs.b2PackW16, a0 := st0.idx }
      obtain ⟨h, f5, s5, hf5, hstep5, hst5, hlt5, hhcur5, hnext5, hpk5, hkept5, hr5⟩ :=
        sub_b2PackW16_spec (s := s4) hpack rfl hx2_0
          (b2NextHOk_preserved hnext0 (by dsimp only [s4]; omega) rfl)
          (fun i hi => hblk0 i (by omega)) hra0 hret hr4
      refine ⟨h, f5, s5, by omega, by dsimp only [s4] at hstep5; omega, hst5, hlt5, hhcur5, hnext5, hpk5, ?_, hr5⟩
      intro a ha; exact hkept5 a ⟨ha.1, ha.2.1⟩
    | succ r ih =>
      intro hrle f st0 hst0 hidx0 hx0 hx2_0 hnext0 hu0 hblk0 hra0 hr
      set k0 : Nat := 16 - (r + 1)
      obtain ⟨f3, hf3, hr3⟩ := elim_copyReg
        (by rw [hst0]; ps_at hsub, 2) (by rw [hst0]; ps_at hsub, 3) (Or.inl rfl) hr
      rw [fsmRegSel_idx] at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 4) hpcsPack
        (by dsimp only; rw [hidx0]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega)
              (by unfold Goldilocks.order; omega) (by omega)) hr3
      dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin_idx (by ps_at hsub, 5) hr4
      dsimp only at hr5
      have ha5 : ((st0.idx.add (Goldilocks.ofNat 1)).add ((Goldilocks.ofNat 1).mul st0.idx)) =
          Goldilocks.ofNat (2 * k0 + 1) := by
        rw [hidx0, gl_regLin_add_imm, show k0 + 1 + k0 = 2 * k0 + 1 by omega]
      rw [ha5] at hr5
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_idx (by ps_at hsub, 6)
        (by rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_mulMem_abs (by ps_at hsub, 7)
        (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_addA0 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      rw [gl_add_pNeg1, gl_ofNat_succ_sub_one] at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_addMem_idx (by ps_at hsub, 9)
        (by rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_copyReg (by ps_at hsub, 10) (by ps_at hsub, 11) (Or.inl rfl) hr9
      rw [fsmRegSel_idx] at hr10; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_idx (by ps_at hsub, 12)
        (by rw [hidx0, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]; unfold H4MemLayout.b2BlkW Goldilocks.order; omega) hr10
      dsimp only at hr11
      obtain ⟨f12, hf12, hr12⟩ := elim_addA0 (by ps_at hsub, 13) hr11
      dsimp only at hr12
      obtain ⟨f13, hf13, hr13⟩ := elim_movIdx (by ps_at hsub, 14) hr12
      dsimp only at hr13
      have hidx_eq : st0.idx.toNat = k0 := by rw [hidx0, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      have hval :
          ((st0.mem (H4MemLayout.b2U32Buf + (Goldilocks.ofNat (2 * k0 + 1)).toNat)).mul
            (st0.mem H4MemLayout.constExtX)).add
          (st0.mem (H4MemLayout.b2U32Buf + (Goldilocks.ofNat (2 * k0)).toNat)) =
          ext5OfU64W (blockWord blk k0) := by
        rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
            gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
            hu0 (2 * k0 + 1) (by omega), hu0 (2 * k0) (by omega), hx0,
            ext5_embed_mul_X, ext5_add_embed_extX]
        rw [blockWord_blockOfWords _ (by omega)]
        dsimp only [ext5OfU64W]
        have hlo := hu_lt (2 * k0) (by omega)
        have hhi := hu_lt (2 * k0 + 1) (by omega)
        rw [u64OfU32Pair_toNat hlo hhi,
            show (u (2 * k0) + 2 ^ 32 * u (2 * k0 + 1)) % 2 ^ 32 = u (2 * k0) by omega,
            show (u (2 * k0) + 2 ^ 32 * u (2 * k0 + 1)) / 2 ^ 32 = u (2 * k0 + 1) by omega]
      rw [hidx_eq, hval] at hr13
      have hnext13 : B2NextHOk { st0 with
          step := st0.step + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1,
          st := pcs.b2PackU32 + 2,
          idx := st0.idx.add (Goldilocks.ofNat 1),
          a0 := st0.idx.add (Goldilocks.ofNat 1),
          e := ext5OfU64W (blockWord blk k0),
          mem := memWrite st0.mem (H4MemLayout.b2BlkW + k0) (ext5OfU64W (blockWord blk k0)) } :=
        b2NextHOk_preserved hnext0 (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2NextH H4MemLayout.b2BlkW; omega)])
      obtain ⟨h, fF, sF, hfF, hstepF, hstF, hltF, hhcurF, hnextF, hpkF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [hidx0, gl_ofNat_add, show k0 + 1 = 16 - r by omega])
          (by dsimp only; rw [mw_ne (by unfold H4MemLayout.constExtX H4MemLayout.b2BlkW; omega), hx0])
          (by dsimp only; rw [mw_ne (by unfold H4MemLayout.constExtX2 H4MemLayout.b2BlkW; omega), hx2_0])
          hnext13
          (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.b2BlkW; omega), hu0 j hj])
          (fun k hk => by
            dsimp only
            by_cases hkeq : k = k0
            · rw [hkeq, mw_eq]
            · rw [mw_ne (by omega), hblk0 k (by omega)])
          (by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL2 H4MemLayout.b2BlkW; omega), hra0])
          hr13
      refine ⟨h, fF, sF, by omega, by dsimp only at hstepF; omega, hstF, hltF, hhcurF, hnextF, hpkF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ⟨ha.1, ha.2.1, by omega⟩]
      dsimp only
      rw [mw_ne (by omega)]
  let s2 : FsmState := { s with
    step := s.step + 1 + 1, st := pcs.b2PackU32 + 1 + 1,
    idx := Goldilocks.ofNat 0, a0 := Goldilocks.ofNat 0 }
  obtain ⟨h, f', s', hf', hstep', hst', hlt', hhcur', hnext', hpk', hkept', hr'⟩ :=
    hloop 16 (le_refl _) (st0 := s2) rfl rfl hx hx2
      (b2NextHOk_preserved hnext (by dsimp only [s2]; omega) rfl)
      hu (fun k hk => by omega) hra hr2
  refine ⟨h, f', s', by omega, by dsimp only [s2] at hstep'; omega, hst', hlt', hhcur', hnext', hpk', ?_, hr'⟩
  intro a ha; exact hkept' a ⟨ha.1, ha.2.1, by omega⟩

/-- `sub_b2_compress_ff`: single-block `isFirst = 1, f0 = 1` compression of `b2BlkW[0..15]`
with byte count `arg0 = tLo` and domain ID `arg1 = domId`, returning `b2HCur` in `ret0`. -/
theorem sub_b2CompFF_spec {pcs : SubPc} {fuel retSt tLo domId : Nat} {blk : Blake2b.Block} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2CompFF (emitSubB2CompFF pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2CompFF)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hblk : MemHasBlockW16 s.mem H4MemLayout.b2BlkW blk)
    (htlo : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat tLo) (htlo_lt : tLo < Goldilocks.order)
    (hdom : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat domId) (hdom_lt : domId < Goldilocks.order)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.b2CompFF + 10 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    tLo < 2 ^ 32 ∧ domId < numBlake2bDomains ∧
    ∃ (h : Nat) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h < 2 ^ 60 ∧
      tape.b2Table h = Blake2b.compress (blake2bDomainH0 domId) blk tLo.toUInt64 0 true ∧
      s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2NextH ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.ret0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨h, f2, s2, hf2, hstep2, hst2, hlt2, hhcur2, hnext2, hpk2, hkept2, hr2⟩ :=
    sub_b2PackW16_spec hpack rfl
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2BlkW H4MemLayout.raL2; omega), hblk i hi])
      (by dsimp only; rw [mw_eq]; rfl)
      (by omega) hr1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by rw [hst2]; ps_at hsub, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  obtain ⟨f4, hf4, hr4⟩ := elim_movA1 (by ps_at hsub, 2) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by ps_at hsub, 3)
    (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at hsub, 4)
    (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨htlo32, hdomLt, hb2Eq, f7, hf7, hr7⟩ := elim_b2Call (by ps_at hsub, 5)
    (by omega) (by omega) hr6
  dsimp only at htlo32 hdomLt hb2Eq hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by ps_at hsub, 6)
    (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_abs (by ps_at hsub, 7)
    (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_ret (by ps_at hsub, 8) (by ps_at hsub, 9)
    (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  have harg0_2 : (s2.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat tLo := by
    rw [hkept2 H4MemLayout.arg0 ⟨by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), htlo]
  have harg1_2 : (s2.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat domId := by
    rw [hkept2 H4MemLayout.arg1 ⟨by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hdom]
  have hhcur_c0 : (s2.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat h := by rw [hhcur2]; rfl
  rw [harg0_2, gl_toNat_ofNat_lt htlo_lt] at htlo32 hb2Eq
  rw [harg1_2, gl_toNat_ofNat_lt hdom_lt] at hdomLt hb2Eq
  rw [hhcur_c0, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk2] at hb2Eq
  simp only [beq_self_eq_true, ↓reduceIte] at hb2Eq
  refine ⟨htlo32, hdomLt rfl, h, f10, _, by omega, ?_, ?_, hlt2, hb2Eq, ?_, ?_, ?_, hr10⟩
  · dsimp only at hstep2 ⊢; omega
  · dsimp only; rw [mw_ne (by decide), hkept2 H4MemLayout.raL0 ⟨by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · dsimp only; rw [mw_eq, hhcur2]
  · exact b2NextHOk_preserved hnext2 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)])
  · intro a ha
    dsimp only; rw [mw_ne ha.2.2.2, hkept2 a ⟨ha.1, ha.2.1⟩]
    dsimp only; rw [mw_ne ha.2.2.1]

end PackSubs

/-! ## 3. Streaming `BLAKE2b-512` Invariant (`B2StreamInv`) & Subroutines -/

section StreamSubs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Addresses outside the core streaming `BLAKE2b-512` buffer/state footprint. -/
def B2StrUnchanged (a : Nat) : Prop :=
  a ≠ H4MemLayout.b2NextH ∧
  a ≠ H4MemLayout.b2IsFirst ∧
  a ≠ H4MemLayout.b2HPrev ∧
  a ≠ H4MemLayout.b2TLo ∧
  a ≠ H4MemLayout.b2WCnt ∧
  a ≠ H4MemLayout.b2ByteAcc ∧
  a ≠ H4MemLayout.b2ByteShift ∧
  a ≠ H4MemLayout.b2HCur ∧
  ¬(H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32) ∧
  ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16)

theorem b2StrUnchanged_lt_378 {a : Nat} (ha : a < 378) : B2StrUnchanged a := by
  unfold B2StrUnchanged H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev
    H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2ByteShift
    H4MemLayout.b2HCur H4MemLayout.b2U32Buf H4MemLayout.b2BlkW
  omega

theorem b2StrUnchanged_488_599 {a : Nat} (h1 : 488 ≤ a) (h2 : a < 600) : B2StrUnchanged a := by
  unfold B2StrUnchanged H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev
    H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2ByteShift
    H4MemLayout.b2HCur H4MemLayout.b2U32Buf H4MemLayout.b2BlkW
  omega

theorem b2StrUnchanged_ge_616 {a : Nat} (ha : 616 ≤ a) : B2StrUnchanged a := by
  unfold B2StrUnchanged H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev
    H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2ByteShift
    H4MemLayout.b2HCur H4MemLayout.b2U32Buf H4MemLayout.b2BlkW
  omega

/-- Exact streaming state invariant for `q` flushed 128-byte blocks, `wCnt ≤ 32` buffered
little-endian `u32` words, and `remB < 4` buffered trailing bytes of `acc : ByteArray`. -/
def B2StreamRaw (tape : FsmTape) (domId : Nat) (acc : ByteArray) (q wCnt remB : Nat)
    (s : FsmState) : Prop :=
  domId < numBlake2bDomains ∧
  acc.size < 2 ^ 32 ∧
  wCnt ≤ 32 ∧ remB < 4 ∧
  128 * q + 4 * wCnt + remB = acc.size ∧
  (s.mem H4MemLayout.b2IsFirst).c0 = Goldilocks.ofNat (if q = 0 then 1 else 0) ∧
  (s.mem H4MemLayout.b2TLo).c0 = Goldilocks.ofNat (128 * q) ∧
  (s.mem H4MemLayout.b2WCnt).c0 = Goldilocks.ofNat wCnt ∧
  s.mem H4MemLayout.b2ByteAcc =
    GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt acc (128 * q + 4 * wCnt) remB)) ∧
  s.mem H4MemLayout.b2ByteShift = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ remB)) ∧
  (∃ hPrev : Nat, hPrev < Goldilocks.order ∧
    (s.mem H4MemLayout.b2HPrev).c0 = Goldilocks.ofNat hPrev ∧
    (q = 0 → hPrev = domId) ∧
    (q > 0 → tape.b2Table hPrev =
      (Blake2b.chainBlocks (blake2bDomainH0 domId)
        (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q).1)) ∧
  (∀ i < wCnt, s.mem (H4MemLayout.b2U32Buf + i) =
    GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt acc (128 * q + 4 * i) 4)))

/-- Full lazy-flush streaming `BLAKE2b-512` invariant (`q = 0 ∨ wCnt > 0 ∨ remB > 0`),
matching RFC 7693 identically at `b2StrFin` for `0`-byte streams and exact `128`-byte multiples. -/
def B2StreamInv (tape : FsmTape) (domId : Nat) (acc : ByteArray) (s : FsmState) : Prop :=
  ∃ q wCnt remB, (q = 0 ∨ wCnt > 0 ∨ remB > 0) ∧ B2StreamRaw tape domId acc q wCnt remB s

theorem b2StreamRaw_mem_congr {domId q wCnt remB : Nat} {acc : ByteArray} {s1 s2 : FsmState}
    (h : B2StreamRaw tape domId acc q wCnt remB s1)
    (heq : ∀ a, ¬ B2StrUnchanged a → s2.mem a = s1.mem a) :
    B2StreamRaw tape domId acc q wCnt remB s2 := by
  rcases h with ⟨hdom, hsz, hw, hrem, hlen, hfir, htlo, hwcnt, hacc, hsh, ⟨hp, hplt, hhp, hp0, hppos⟩, hbuf⟩
  have hnot : ∀ a, a = H4MemLayout.b2IsFirst ∨ a = H4MemLayout.b2TLo ∨ a = H4MemLayout.b2WCnt ∨
      a = H4MemLayout.b2ByteAcc ∨ a = H4MemLayout.b2ByteShift ∨ a = H4MemLayout.b2HPrev ∨
      (H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32) → ¬ B2StrUnchanged a := by
    intro a ha hu
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | hrange
    · exact hu.2.1 rfl
    · exact hu.2.2.2.1 rfl
    · exact hu.2.2.2.2.1 rfl
    · exact hu.2.2.2.2.2.1 rfl
    · exact hu.2.2.2.2.2.2.1 rfl
    · exact hu.2.2.1 rfl
    · exact hu.2.2.2.2.2.2.2.2.1 hrange
  refine ⟨hdom, hsz, hw, hrem, hlen, ?_, ?_, ?_, ?_, ?_, ⟨hp, hplt, ?_, hp0, hppos⟩, ?_⟩
  · rw [heq _ (hnot _ (Or.inl rfl))]; exact hfir
  · rw [heq _ (hnot _ (Or.inr (Or.inl rfl)))]; exact htlo
  · rw [heq _ (hnot _ (Or.inr (Or.inr (Or.inl rfl))))]; exact hwcnt
  · rw [heq _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hacc
  · rw [heq _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact hsh
  · rw [heq _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; exact hhp
  · intro i hi
    rw [heq _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))]
    exact hbuf i hi

theorem b2StreamInv_mem_congr {domId : Nat} {acc : ByteArray} {s1 s2 : FsmState}
    (h : B2StreamInv tape domId acc s1)
    (heq : ∀ a, ¬ B2StrUnchanged a → s2.mem a = s1.mem a) :
    B2StreamInv tape domId acc s2 := by
  rcases h with ⟨q, wCnt, remB, hne, hraw⟩
  exact ⟨q, wCnt, remB, hne, b2StreamRaw_mem_congr hraw heq⟩

/-- `sub_b2_stream_init`: initializes `B2StreamInv tape domId ByteArray.empty s'`. -/
theorem sub_b2StrInit_spec {pcs : SubPc} {fuel retSt domId : Nat} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2StrInit (emitSubB2StrInit pcs))
    (hst : s.st = pcs.b2StrInit)
    (hdom : (s.mem H4MemLayout.b2Dom).c0 = Goldilocks.ofNat domId)
    (hdom_lt : domId < numBlake2bDomains)
    (hnext : B2NextHOk s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      B2StreamInv tape domId ByteArray.empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem B2StrUnchanged ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hsub, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at hsub, 3)
    (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hsub, 4)
    (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_abs (by ps_at hsub, 5)
    (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_abs (by ps_at hsub, 6)
    (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_ret (by ps_at hsub, 7) (by ps_at hsub, 8)
    (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  refine ⟨f8, _, by omega, ?_, ?_, ?_, ?_, ?_, hr8⟩
  · dsimp only; omega
  · dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      mw_ne (by decide), mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · refine ⟨0, 0, 0, Or.inl rfl, hdom_lt, by decide, by omega, by omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        mw_ne (by decide), mw_eq]; rfl
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
    · dsimp only
      rw [mw_ne (by decide), mw_eq]; rfl
    · refine ⟨domId, by unfold numBlake2bDomains Goldilocks.order at *; omega, ?_, fun _ => rfl, fun h => by omega⟩
      dsimp only
      rw [mw_eq, mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        mw_ne (by decide), mw_ne (by decide), hdom]
    · intro i hi; omega
  · exact b2NextHOk_preserved hnext (by dsimp only; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
  · intro a ha
    dsimp only
    rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.1,
      mw_ne ha.2.2.2.2.1, mw_ne ha.2.2.2.1, mw_ne ha.2.1]

/-- `sub_b2_flush_block`: flushes the full 32-word (`128`-byte) buffer `b2U32Buf[0..31]`
as a non-final compression (`f0 = 0`), advancing `q → q + 1`, `wCnt = 32 → 0`, preserving `remB`. -/
theorem sub_b2FlushBlk_spec {pcs : SubPc} {fuel retSt domId q remB : Nat} {acc : ByteArray} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2FlushBlk)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hraw : B2StreamRaw tape domId acc q 32 remB s)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      B2StreamRaw tape domId acc (q + 1) 0 remB s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hraw with ⟨hdom, hsz, _, hrem, hlen, hfir, htlo, _, hacc, hsh, ⟨hPrev, hpLt, hhp, hp0, hppos⟩, hbuf⟩
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at hsub, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2)
    (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  let u : Nat → Nat := fun j => u32PrefixAt acc (128 * q + 4 * j) 4
  obtain ⟨h, f4, s4, hf4, hstep4, hst4, hlt4, hhcur4, hnext4, hpk4, hkept4, hr4⟩ :=
    sub_b2PackU32_spec (u := u) hpackU hpackW rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (fun j _ => u32PrefixAt_lt acc (128 * q + 4 * j) 4 (le_refl _))
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.raL2; omega),
        mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.tmpSt; omega), hbuf j hj])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsW hr3
  have hblkEq : blockOfWords (fun k => u64OfU32Pair (u (2 * k)) (u (2 * k + 1))) =
      Blake2b.bytesBlock acc (128 * q) := blockOfWords_u32_eq_bytesBlock acc (128 * q)
  rw [hblkEq] at hpk4
  have hs4_kept : ∀ a, a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2NextH →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.tmpSt →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) → s4.mem a = s.mem a := by
    intro a h1 h2 h3 h4 h5
    rw [hkept4 a ⟨h1, h2, h5⟩]; dsimp only; rw [mw_ne h3, mw_ne h4]
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by rw [hst4]; ps_at hsub, 3)
    (gl_lt_order_of_le_65536 (by decide)) hr4
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeA0_abs (by ps_at hsub, 4)
    (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 5)
    (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  have htlo4 : (s4.mem H4MemLayout.b2TLo).c0 = Goldilocks.ofNat (128 * q) := by
    rw [hs4_kept _ (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2TLo H4MemLayout.b2BlkW; omega), htlo]
  have hfir4 : (s4.mem H4MemLayout.b2IsFirst).c0 = Goldilocks.ofNat (if q = 0 then 1 else 0) := by
    rw [hs4_kept _ (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2IsFirst H4MemLayout.b2BlkW; omega), hfir]
  have hhp4 : (s4.mem H4MemLayout.b2HPrev).c0 = Goldilocks.ofNat hPrev := by
    rw [hs4_kept _ (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega), hhp]
  have htmp4 : (s4.mem H4MemLayout.tmpSt).c0 = Goldilocks.ofNat retSt := by
    rw [hkept4 _ ⟨by decide, by decide, by unfold H4MemLayout.tmpSt H4MemLayout.b2BlkW; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq, hra]
  -- Shared continuation from `b + 17` (`sbuf_c_done`):
  have hdone : ∀ {fD : Nat} {sD : FsmState},
      sD.st = pcs.b2FlushBlk + 17 →
      s4.step < sD.step →
      sD.mem = memWrite s4.mem H4MemLayout.b2TLo
        (GoldilocksExt5.embed ((s4.mem H4MemLayout.b2TLo).c0.add (Goldilocks.ofNat 128))) →
      tape.b2Table h =
        (Blake2b.chainBlocks (blake2bDomainH0 domId)
          (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 (q + 1)).1 →
      runWhirVerFsmFuel table pubIo memSize tape fD sD = some true →
      ∃ f' s', f' < fD ∧ s.step < s'.step ∧ s'.st = retSt ∧
        B2StreamRaw tape domId acc (q + 1) 0 remB s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro fD sD hstD hstepD hmD hb2D hrD
    obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstD]; ps_at hsub, 17)
      (gl_lt_order_of_le_65536 (by decide)) hrD
    obtain ⟨_, fb, hfb, hrb⟩ := elim_storeE_abs (by ps_at hsub, 18)
      (gl_lt_order_of_le_65536 (by decide)) hra'
    dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_storeImm_abs (by ps_at hsub, 19)
      (gl_lt_order_of_le_65536 (by decide)) hrb
    dsimp only at hrc
    obtain ⟨_, fd, hfd, hrd⟩ := elim_storeImm_abs (by ps_at hsub, 20)
      (gl_lt_order_of_le_65536 (by decide)) hrc
    dsimp only at hrd
    obtain ⟨_, fe, hfe, hre⟩ := elim_ret (by ps_at hsub, 21) (by ps_at hsub, 22)
      (gl_lt_order_of_le_65536 (by decide)) hrd
    dsimp only at hre
    refine ⟨fe, _, by omega, ?_, ?_, ?_, ?_, ?_, hre⟩
    · dsimp only at hstep4 ⊢; omega
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hmD, mw_ne (by decide),
        htmp4, gl_toNat_ofNat_lt hret]
    · refine ⟨hdom, hsz, by omega, hrem, by omega, ?_, ?_, ?_, ?_, ?_,
        ⟨h, by unfold Goldilocks.order; omega, ?_, fun h0 => by omega, fun _ => hb2D⟩,
        fun i hi => by omega⟩
      · dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hmD, mw_eq]
        dsimp only [GoldilocksExt5.embed]
        rw [htlo4, gl_ofNat_add, show 128 * q + 128 = 128 * (q + 1) by omega]
      · dsimp only; rw [mw_eq]; rfl
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hmD, mw_ne (by decide),
          hs4_kept _ (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2ByteAcc H4MemLayout.b2BlkW; omega),
          hacc, show 128 * q + 4 * 32 = 128 * (q + 1) + 4 * 0 by omega]
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hmD, mw_ne (by decide),
          hs4_kept _ (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2ByteShift H4MemLayout.b2BlkW; omega),
          hsh]
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hmD, mw_ne (by decide), hhcur4]; rfl
    · exact b2NextHOk_preserved hnext4 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hmD, mw_ne (by decide)])
    · intro a ha
      dsimp only
      rw [mw_ne ha.1.2.2.2.2.1, mw_ne ha.1.2.1, mw_ne ha.1.2.2.1, hmD, mw_ne ha.1.2.2.2.1,
        hs4_kept a ha.1.2.2.2.2.2.2.2.1 ha.1.1 ha.2.1 ha.2.2 ha.1.2.2.2.2.2.2.2.2.2]
  -- Branch on `q = 0` (`b2IsFirst = 1`) vs `q > 0` (`b2IsFirst = 0`):
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨f8, hf8, hr8⟩ := elim_brEq_taken (by ps_at hsub, 6) (by omega)
      (by dsimp only; rw [mw_ne (by decide), hfir4]; rfl) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨f10, hf10, hr10⟩ := elim_movA1 (by ps_at hsub, 13) hr9
    dsimp only at hr10
    obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr10
    dsimp only at hr11
    obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr11
    dsimp only at hr12
    obtain ⟨_, _, hb2Eq, f13, hf13, hr13⟩ := elim_b2Call (by ps_at hsub, 16) (by omega) (by omega) hr12
    dsimp only at hb2Eq hr13
    rw [mw_ne (by decide), hhcur4, mw_eq, mw_ne (by decide)] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk4,
      htlo4, gl_ofNat_add, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      hhp4, hp0 rfl, gl_toNat_ofNat_lt (by unfold numBlake2bDomains Goldilocks.order at *; omega)] at hb2Eq
    simp only [beq_self_eq_true, ↓reduceIte] at hb2Eq
    have hcb1 : (Blake2b.chainBlocks (blake2bDomainH0 domId)
        (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 1).1 =
        Blake2b.compress (blake2bDomainH0 domId) (Blake2b.bytesBlock acc 0) 128 0 false := by
      simp [Blake2b.chainBlocks, Blake2b.addCounter]
    rw [show 128 * 0 + 128 = 128 from rfl] at hb2Eq
    have hcbEq : tape.b2Table h =
        (Blake2b.chainBlocks (blake2bDomainH0 domId) (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 1).1 := by
      rw [hcb1]; exact hb2Eq
    obtain ⟨f', s', hf', hstep', hst', hraw', hnext', hkept', hr'⟩ :=
      hdone rfl (by dsimp only; omega) rfl hcbEq hr13
    exact ⟨f', s', by omega, hstep', hst', hraw', hnext', hkept', hr'⟩
  · have hqpos : q > 0 := Nat.pos_of_ne_zero hq0
    obtain ⟨f8, hf8, hr8⟩ := elim_brEq_notTaken (by ps_at hsub, 6) (by omega)
      (by dsimp only; rw [mw_ne (by decide), hfir4]; simp only [hq0, ↓reduceIte]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by omega)) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨f10, hf10, hr10⟩ := elim_movA1 (by ps_at hsub, 8) hr9
    dsimp only at hr10
    obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr10
    dsimp only at hr11
    obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr11
    dsimp only at hr12
    obtain ⟨_, _, hb2Eq, f13, hf13, hr13⟩ := elim_b2Call (by ps_at hsub, 11) (by omega) (by omega) hr12
    dsimp only at hb2Eq hr13
    rw [mw_ne (by decide), hhcur4, mw_eq, mw_ne (by decide)] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk4,
      htlo4, gl_ofNat_add, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      hhp4, gl_toNat_ofNat_lt hpLt, hppos hqpos] at hb2Eq
    simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hb2Eq
    have hcbStep := chainBlocks_step_append (blake2bDomainH0 domId)
      (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q
    have hcbCnt := chainBlocks_counter_small (blake2bDomainH0 domId)
      (fun i => Blake2b.bytesBlock acc (128 * i)) q (by omega)
    rcases hcb : Blake2b.chainBlocks (blake2bDomainH0 domId)
      (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q with ⟨hC, tC, tHiC⟩
    rw [hcb] at hcbCnt hcbStep hb2Eq
    simp only [Prod.mk.injEq] at hcbCnt
    rcases hcbCnt with ⟨rfl, rfl⟩
    dsimp only [Blake2b.addCounter] at hcbStep
    have hadd128 : (128 * q).toUInt64 + 128 = (128 * q + 128).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, nat_toUInt64_toNat, nat_toUInt64_toNat]
      have h128 : (128 : UInt64).toNat = 128 := rfl
      rw [h128, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnotlt : ¬((128 * q + 128).toUInt64 < (128 * q).toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, nat_toUInt64_toNat, nat_toUInt64_toNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hadd128, show (if (128 * q + 128).toUInt64 < (128 * q).toUInt64 then (0 : UInt64) + 1 else 0) = 0 from by
      simp only [hnotlt, ↓reduceIte]] at hcbStep
    have hcbEq : tape.b2Table h =
        (Blake2b.chainBlocks (blake2bDomainH0 domId)
          (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 (q + 1)).1 := by
      rw [hcbStep]; dsimp only; simpa [Nat.zero_add] using hb2Eq
    obtain ⟨f', s', hf', hstep', hst', hraw', hnext', hkept', hr'⟩ :=
      hdone rfl (by dsimp only; omega) rfl hcbEq hr13
    exact ⟨f', s', by omega, hstep', hst', hraw', hnext', hkept', hr'⟩

/-- `sub_b2_push_u32`: appends `u32LEBytes w` (stored in `subT0`, `w < 2^32`) to an aligned
(`remB = 0`) streaming accumulator, lazily flushing if `wCnt = 32`, returning via `raL1`. -/
theorem sub_b2PushU32_spec {pcs : SubPc} {fuel retSt domId q wCnt w : Nat} {acc : ByteArray} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PushU32)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hraw : B2StreamRaw tape domId acc q wCnt 0 s)
    (hsz4 : acc.size + 4 < 2 ^ 32)
    (hw_lt : w < 2 ^ 32)
    (hw : s.mem H4MemLayout.subT0 = GoldilocksExt5.embed (Goldilocks.ofNat w))
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsP : pcs.b2PushU32 + 9 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∃ q' wCnt', wCnt' > 0 ∧ B2StreamRaw tape domId (acc ++ u32LEBytes w) q' wCnt' 0 s') ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Shared store-and-return tail starting at `pcs.b2PushU32 + 3` when `wCnt0 < 32`:
  have htail : ∀ {q0 wCnt0 f0 : Nat} {s0 : FsmState},
      s0.st = pcs.b2PushU32 + 3 →
      s.step < s0.step →
      wCnt0 < 32 →
      B2StreamRaw tape domId acc q0 wCnt0 0 s0 →
      B2NextHOk s0 →
      s0.mem H4MemLayout.subT0 = GoldilocksExt5.embed (Goldilocks.ofNat w) →
      (s0.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt →
      MemKept s.mem s0.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt) →
      runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true →
      ∃ f' s', f' < f0 ∧ s.step < s'.step ∧ s'.st = retSt ∧
        (∃ q' wCnt', wCnt' > 0 ∧ B2StreamRaw tape domId (acc ++ u32LEBytes w) q' wCnt' 0 s') ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro q0 wCnt0 f0 s0 hst0 hstep0 hw0 hraw0 hnext0 hsub0 hra0 hkept0 hr0
    rcases hraw0 with ⟨hdom, _, _, _, hlen0, hfir0, htlo0, hwcnt0, hacc0, hsh0, ⟨hp, hplt, hhp, hp0, hppos⟩, hbuf0⟩
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 3)
      (gl_lt_order_of_le_65536 (by decide)) hr0
    obtain ⟨_, f2, hf2, hr2⟩ := elim_loadE_abs (by ps_at hsub, 4)
      (gl_lt_order_of_le_65536 (by decide)) hr1
    dsimp only at hr2
    have hwc_n : (s0.mem H4MemLayout.b2WCnt).c0.toNat = wCnt0 := by
      rw [hwcnt0, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeE_idx (by ps_at hsub, 5)
      (by rw [hwc_n]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeA0_abs (by ps_at hsub, 6)
      (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 7) (by ps_at hsub, 8)
      (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    rw [hwc_n] at hr5
    have hszNew : (acc ++ u32LEBytes w).size = acc.size + 4 := by
      rw [ByteArray.size_append, u32LEBytes_size]
    refine ⟨f5, _, by omega, ?_, ?_, ⟨q0, wCnt0 + 1, by omega, ?_⟩, ?_, ?_, hr5⟩
    · dsimp only; omega
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.raL1 H4MemLayout.b2U32Buf; omega),
        hra0, gl_toNat_ofNat_lt hret]
    · refine ⟨hdom, by rw [hszNew]; omega, by omega, by omega, by rw [hszNew]; omega, ?_, ?_, ?_, ?_, ?_,
        ⟨hp, hplt, ?_, hp0, ?_⟩, ?_⟩
      · dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2IsFirst H4MemLayout.b2U32Buf; omega), hfir0]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2TLo H4MemLayout.b2U32Buf; omega), htlo0]
      · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [hwcnt0, gl_ofNat_add]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2ByteAcc H4MemLayout.b2U32Buf; omega), hacc0]; rfl
      · dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2ByteShift H4MemLayout.b2U32Buf; omega), hsh0]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2HPrev H4MemLayout.b2U32Buf; omega), hhp]
      · intro hqpos
        rw [hppos hqpos]
        apply congrArg Prod.fst
        exact chainBlocks_congr _ 0 0 0 q0 (fun i hi => bytesBlock_congr fun k hk => by
          simp only [Nat.zero_add]; exact (byteOrZero_append_left (by omega)).symm)
      · intro i hi
        dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.b2WCnt; omega)]
        by_cases hieq : i = wCnt0
        · rw [hieq, mw_eq, hsub0, show 128 * q0 + 4 * wCnt0 = acc.size by omega,
            u32PrefixAt_4_u32LEBytes hw_lt]
        · rw [mw_ne (by omega), hbuf0 i (by omega), u32PrefixAt_append_left (le_refl _) (by omega)]
    · exact b2NextHOk_preserved hnext0 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2NextH H4MemLayout.b2U32Buf; omega)])
    · intro a ha
      dsimp only
      rw [mw_ne ha.1.2.2.2.2.1, mw_ne (by intro heq; exact ha.1.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩),
        hkept0 a ha]
  -- Entry: load `b2WCnt`, branch on `= 32`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  by_cases hfull : wCnt = 32
  · subst hfull
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 1) (by omega)
      (by dsimp only; exact hraw.2.2.2.2.2.2.2.1) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2)
      (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, s4, hf4, hstep4, hst4, hraw4, hnext4, hkept4, hr4⟩ :=
      sub_b2FlushBlk_spec hfl hpackU hpackW rfl
        (by dsimp only; rw [mw_ne (by decide), hx])
        (by dsimp only; rw [mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (b2StreamRaw_mem_congr hraw fun a ha => by
          dsimp only; rw [mw_ne (by intro heq; subst heq; exact ha (b2StrUnchanged_lt_378 (by decide)))])
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsF hpcsW hr3
    obtain ⟨f', s', hf', hstep', hst', hres', hnext', hkept', hr'⟩ :=
      htail hst4 (by dsimp only at hstep4; omega) (by omega) hraw4 hnext4
        (by rw [hkept4 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hw])
        (by rw [hkept4 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hra])
        (fun a ha => by rw [hkept4 a ha]; dsimp only; rw [mw_ne ha.2.1]) hr4
    exact ⟨f', s', by omega, hstep', hst', hres', hnext', hkept', hr'⟩
  · have hlt32 : wCnt < 32 := by have := hraw.2.2.1; omega
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 1) (by omega)
      (by dsimp only; rw [hraw.2.2.2.2.2.2.2.1]
          exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hfull) hr1
    dsimp only at hr2
    let s2 : FsmState := { s with
      step := s.step + 1 + 1, st := pcs.b2PushU32 + 3, a0 := (s.mem H4MemLayout.b2WCnt).c0 }
    obtain ⟨f', s', hf', hstep', hst', hres', hnext', hkept', hr'⟩ :=
      htail (s0 := s2) rfl (by dsimp only [s2]; omega) hlt32 (b2StreamRaw_mem_congr hraw (fun _ _ => rfl))
        (b2NextHOk_preserved hnext (by dsimp only [s2]; omega) rfl)
        hw hra (fun _ _ => rfl) hr2
    exact ⟨f', s', by omega, hstep', hst', hres', hnext', hkept', hr'⟩

/-- `sub_b2_push_byte`: appends a single byte `b : UInt8` (stored in `subT1`) to an arbitrary
`B2StreamInv tape domId acc s`, returning via `raL1`. -/
theorem sub_b2PushByte_spec {pcs : SubPc} {fuel retSt domId : Nat} {acc : ByteArray} {b : UInt8}
    {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PushByte (emitSubB2PushByte pcs))
    (hpushU : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PushByte)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hinv : B2StreamInv tape domId acc s)
    (hsz1 : acc.size + 1 < 2 ^ 32)
    (hb : s.mem H4MemLayout.subT1 = GoldilocksExt5.embed (Goldilocks.ofNat b.toNat))
    (hra : (s.mem H4MemLayout.raL1).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsB : pcs.b2PushByte + 14 < Goldilocks.order)
    (hpcsP : pcs.b2PushU32 + 9 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      B2StreamInv tape domId (acc.push b) s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subT0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hinv with ⟨q, wCnt, remB, _, hraw⟩
  rcases hraw with ⟨hdom, hsz, hwLe, hrem, hlen, hfir, htlo, hwcnt, hacc, hsh, ⟨hp, hplt, hhp, hp0, hppos⟩, hbuf⟩
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_mulMem_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_addMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeE_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  have hnewAcc : ((s.mem H4MemLayout.subT1).mul (s.mem H4MemLayout.b2ByteShift)).add
      (s.mem H4MemLayout.b2ByteAcc) =
      GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt (acc.push b) (128 * q + 4 * wCnt) (remB + 1))) := by
    rw [hb, hsh, hacc, ext5_embed_mul_embed, ext5_embed_add_embed, gl_ofNat_mul, gl_ofNat_add,
      u32PrefixAt_push_step hrem hlen]
    rw [show b.toNat * 256 ^ remB + u32PrefixAt acc (128 * q + 4 * wCnt) remB =
      u32PrefixAt acc (128 * q + 4 * wCnt) remB + 256 ^ remB * b.toNat by ring]
  rw [hnewAcc] at hr5
  have hsh5 : (memWrite s.mem H4MemLayout.b2ByteAcc
      (GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt (acc.push b) (128 * q + 4 * wCnt) (remB + 1))))
      H4MemLayout.b2ByteShift).c0 = Goldilocks.ofNat (256 ^ remB) := by
    rw [mw_ne (by decide), hsh]; rfl
  by_cases hrem3 : remB = 3
  · subst hrem3
    obtain ⟨f6, hf6, hr6⟩ := elim_brEq_taken (by ps_at hsub, 5) (by omega)
      (by dsimp only; exact hsh5) hr5
    dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    set base : Nat := 128 * q + 4 * wCnt
    set accBase : ByteArray := acc.extract 0 base
    set wFull : Nat := u32PrefixAt (acc.push b) base 4
    have haccBaseSz : accBase.size = base := by rw [ByteArray.size_extract]; omega
    have hjoin : accBase ++ u32LEBytes wFull = acc.push b := byteArray_extract_append_u32 hlen
    have hbzEq : ∀ pos, pos < base →
        LittleEndian.byteOrZero acc pos = LittleEndian.byteOrZero accBase pos := fun pos hpos => by
      unfold LittleEndian.byteOrZero
      have h1 : pos < acc.size := by omega
      have h2 : pos < accBase.size := by omega
      simp only [h1, h2, ↓reduceDIte]
      change acc[pos]'h1 = (acc.extract 0 base)[pos]'h2
      simp only [ByteArray.getElem_extract, Nat.zero_add]
    let m10 : Nat → GoldilocksExt5 :=
      memWrite (memWrite (memWrite (memWrite s.mem H4MemLayout.b2ByteAcc
        (GoldilocksExt5.embed (Goldilocks.ofNat wFull)))
        H4MemLayout.subT0 (GoldilocksExt5.embed (Goldilocks.ofNat wFull)))
        H4MemLayout.b2ByteAcc (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        H4MemLayout.b2ByteShift (GoldilocksExt5.embed (Goldilocks.ofNat 1))
    have hm10_other : ∀ a, a ≠ H4MemLayout.b2ByteShift → a ≠ H4MemLayout.b2ByteAcc →
        a ≠ H4MemLayout.subT0 → m10 a = s.mem a := fun a h1 h2 h3 => by
      dsimp only [m10]; rw [mw_ne h1, mw_ne h2, mw_ne h3, mw_ne h2]
    rw [mw_eq, hsh5] at hr10
    have hrawBase : B2StreamRaw tape domId accBase q wCnt 0
        { s with
          step := s.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.b2PushU32,
          a0 := Goldilocks.ofNat (256 ^ 3),
          e := GoldilocksExt5.embed (Goldilocks.ofNat wFull), mem := m10 } := by
      refine ⟨hdom, by omega, hwLe, by omega, by omega, ?_, ?_, ?_, ?_, ?_,
        ⟨hp, hplt, ?_, hp0, ?_⟩, ?_⟩
      · dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), hfir]
      · dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), htlo]
      · dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), hwcnt]
      · dsimp only [m10]; rw [mw_ne (by decide), mw_eq]; rfl
      · dsimp only [m10]; rw [mw_eq]; rfl
      · dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), hhp]
      · intro hqpos
        rw [hppos hqpos]
        apply congrArg Prod.fst
        exact chainBlocks_congr _ 0 0 0 q (fun i hi => bytesBlock_congr fun k hk => by
          simp only [Nat.zero_add]; exact hbzEq _ (by omega))
      · intro i hi
        dsimp only
        rw [hm10_other _ (by unfold H4MemLayout.b2U32Buf H4MemLayout.b2ByteShift; omega)
          (by unfold H4MemLayout.b2U32Buf H4MemLayout.b2ByteAcc; omega)
          (by unfold H4MemLayout.b2U32Buf H4MemLayout.subT0; omega), hbuf i hi]
        apply congrArg GoldilocksExt5.embed; apply congrArg Goldilocks.ofNat
        unfold u32PrefixAt
        rw [hbzEq _ (by omega), hbzEq _ (by omega), hbzEq _ (by omega), hbzEq _ (by omega)]
    obtain ⟨f', s', hf', hstep', hst', ⟨q', wCnt', hwPos', hraw'⟩, hnext', hkept', hr'⟩ :=
      sub_b2PushU32_spec hpushU hfl hpackU hpackW rfl
        (by dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), hx])
        (by dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only; omega)
          (by dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide)]))
        hrawBase (by omega) (u32PrefixAt_lt _ _ 4 (le_refl _))
        (by dsimp only [m10]; rw [mw_ne (by decide), mw_ne (by decide), mw_eq])
        (by dsimp only; rw [hm10_other _ (by decide) (by decide) (by decide), hra])
        hret hpcsP hpcsF hpcsW hr10
    rw [hjoin] at hraw'
    refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst',
      ⟨q', wCnt', 0, Or.inr (Or.inl hwPos'), hraw'⟩, hnext', ?_, hr'⟩
    intro a ha
    rw [hkept' a ⟨ha.1, ha.2.1, ha.2.2.1⟩]
    dsimp only
    exact hm10_other a ha.1.2.2.2.2.2.2.1 ha.1.2.2.2.2.2.1 ha.2.2.2
  · have hremLt3 : remB < 3 := by omega
    have hpowNe : 256 ^ remB ≠ 16777216 := by
      rcases (show remB = 0 ∨ remB = 1 ∨ remB = 2 by omega) with rfl | rfl | rfl <;> decide
    obtain ⟨f6, hf6, hr6⟩ := elim_brEq_notTaken (by ps_at hsub, 5) (by omega)
      (by dsimp only; rw [hsh5]
          exact gl_ofNat_ne_of_ne (by rcases (show remB = 0 ∨ remB = 1 ∨ remB = 2 by omega) with rfl | rfl | rfl <;> decide)
            (by decide) hpowNe) hr5
    dsimp only at hr6
    obtain ⟨f7, hf7, hr7⟩ := elim_regLin_a0 (by ps_at hsub, 6) hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_ret (by ps_at hsub, 8) (by ps_at hsub, 9)
      (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    have hszP : (acc.push b).size = acc.size + 1 := ByteArray.size_push
    refine ⟨f9, _, by omega, ?_, ?_, ⟨q, wCnt, remB + 1, Or.inr (Or.inr (by omega)), ?_⟩, ?_, ?_, hr9⟩
    · dsimp only; omega
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
    · refine ⟨hdom, by omega, hwLe, by omega, by omega, ?_, ?_, ?_, ?_, ?_,
        ⟨hp, hplt, ?_, hp0, ?_⟩, ?_⟩
      · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hfir]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), htlo]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hwcnt]
      · dsimp only; rw [mw_ne (by decide), mw_eq]
      · dsimp only; rw [mw_eq]; apply congrArg GoldilocksExt5.embed
        rw [hsh5, gl_regLin_scale_self, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
          gl_add_zero, show (255 + 1) * 256 ^ remB = 256 ^ (remB + 1) by rw [Nat.pow_succ]; ring]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhp]
      · intro hqpos
        rw [hppos hqpos]
        apply congrArg Prod.fst
        exact chainBlocks_congr _ 0 0 0 q (fun i hi => bytesBlock_congr fun k hk => by
          simp only [Nat.zero_add]; exact (byteOrZero_push_lt (by omega)).symm)
      · intro i hi
        dsimp only
        rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.b2ByteShift; omega),
          mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.b2ByteAcc; omega),
          hbuf i hi, u32PrefixAt_push_prefix (le_refl _) (by omega)]
    · exact b2NextHOk_preserved hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
    · intro a ha
      dsimp only; rw [mw_ne ha.1.2.2.2.2.2.2.1, mw_ne ha.1.2.2.2.2.2.1]


end StreamSubs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
