/-
  Formal Verification of `Cryptix.CertiBlake2b` (100% Mathlib-free, `Init`/`Std`-only).

  Provides full `Blake3/Pure/Proofs.lean`-parity+ kernel-checked theorems covering:
  1. **Byte / Word / Digest Codec:**
     - `ByteArray` algebra (`byteOrZero`, `extract`, `append`, `push`)
     - Little-endian `word64` byte-value characterization (`word64_toNat`, `word64_toNat_eq_littleEndian`,
       `word64_byte`, `word64_eq_iff`)
     - `pushWord64` / `pushWord32` exact byte-list & length theorems, `word64_pushWord64`,
       `word64_of_bytes` round-trip
     - `Digest64.ofBytes?_toBytes`, `Digest64.toBytes_ofBytes?`, `Digest64.toBytes_injective`,
       `Digest64.ofBytes?_some_iff`, `Digest64.ofBytesAt?_append`, `Digest64.ofBytesAt?_some_iff`
     - `bytesBlock` byte-level characterization, `bytesBlock_eq_of_extract`, and
       `pair64Block_eq_bytesBlock : bytesBlock (left.toBytes ++ right.toBytes) 0 = pair64Block left right`
  2. **Compression Core:**
     - `rotR64` bit-level `BitVec` and `Nat` shift-mask specifications for all `0 < n < 64`
     - `sigmaBlock` exact bijection / word-permutation (`sigmaIdx_left_inv`, `sigmaIdx_right_inv`,
       `sigmaBlock_toList_perm`, `sigmaBlock_injective`, `sigmaBlock_surjective`, `sigmaBlock_periodic`)
     - `mix`, `roundCol`, `roundDiag`, `roundsFrom`, `initCompressState`, `finalizeCompress`
       framing & injectivity lemmas
     - `addCounter` exact 128-bit arithmetic modulo `2^128` and no-overflow corollary
  3. **RFC 7693 Parameter Block & Block-Chaining Relational Spec:**
     - `initState` word-by-word injectivity across `(outLen, keyLen, salt, personal)` for
       `salt.size ≤ 16 ∧ personal.size ≤ 16`
     - `chainBlocks` splitting/composition, congruence, shift, and 128-bit counter invariant
     - Relational `HashReads` (`BlockChainSpec`) mirroring `Blake3/Pure/Proofs.lean`'s
       `ChunkReads` + `chunkLoop_iff`, characterizing `hashBlocksFrom`, `hashWithInit`,
       `hashWithSaltPersonal`, `hashKeyedWithSaltPersonal`, `hashChecked` (including exact
       output size and `outLen = 64` agreement with `hashKeyedWithSaltPersonal`), and
       `hashPair64WithSaltPersonal_eq_hashWithSaltPersonal` for ALL `(left, right : Digest64)`!

  Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

module

public import Cryptix.CertiBlake2b

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiBlake2b

/-! ## 1. `ByteArray` Algebra & `byteOrZero` Lemmas -/

theorem byteArray_ext_getElem {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i ha hb
    exact hget i ha hb

theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  apply ByteArray.ext
  exact Array.toList_inj.mp h

theorem byteArray_size_eq_toList_length (b : ByteArray) : b.size = b.data.toList.length := by
  rw [ByteArray.size, Array.length_toList]

theorem byteArray_size_empty : ByteArray.empty.size = 0 := rfl

theorem byteArray_emptyWithCapacity_eq_empty (c : Nat) :
    ByteArray.emptyWithCapacity c = ByteArray.empty := by
  apply byteArray_ext_toList
  rfl

theorem byteArray_empty_append (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply byteArray_ext_getElem
  · rw [ByteArray.size_append, byteArray_size_empty, Nat.zero_add]
  · intro i ha hb
    rw [ByteArray.getElem_append_right (by rw [byteArray_size_empty]; exact Nat.zero_le i)]
    simp only [byteArray_size_empty, Nat.sub_zero]

theorem byteArray_append_empty (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply byteArray_ext_getElem
  · rw [ByteArray.size_append, byteArray_size_empty, Nat.add_zero]
  · intro i ha hb
    exact ByteArray.getElem_append_left hb

theorem byteArray_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply byteArray_ext_getElem
  · simp only [ByteArray.size_append]; omega
  · intro i h1 h2
    by_cases hia : i < a.size
    · have hiab : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
      rw [ByteArray.getElem_append_left hiab, ByteArray.getElem_append_left hia,
          ByteArray.getElem_append_left hia]
    · by_cases hiab : i < (a ++ b).size
      · have hge : a.size ≤ i := by omega
        have hib : i - a.size < b.size := by rw [ByteArray.size_append] at hiab; omega
        rw [ByteArray.getElem_append_left hiab, ByteArray.getElem_append_right hge,
            ByteArray.getElem_append_right hge, ByteArray.getElem_append_left hib]
      · have hge_ab : (a ++ b).size ≤ i := by omega
        have hge_a : a.size ≤ i := by rw [ByteArray.size_append] at hge_ab; omega
        have hge_b : b.size ≤ i - a.size := by rw [ByteArray.size_append] at hge_ab; omega
        rw [ByteArray.getElem_append_right hge_ab, ByteArray.getElem_append_right hge_a,
            ByteArray.getElem_append_right hge_b]
        congr 1
        rw [ByteArray.size_append]; omega

theorem byteArray_toList_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  apply List.ext_getElem
  · rw [← byteArray_size_eq_toList_length, List.length_append,
        ← byteArray_size_eq_toList_length, ← byteArray_size_eq_toList_length, ByteArray.size_append]
  · intro i h1 h2
    have h1' : i < (a ++ b).size := by rw [byteArray_size_eq_toList_length]; exact h1
    change (a ++ b)[i]'h1' = (a.data.toList ++ b.data.toList)[i]'h2
    by_cases hia : i < a.size
    · have hia' : i < a.data.toList.length := by rw [← byteArray_size_eq_toList_length]; exact hia
      rw [ByteArray.getElem_append_left hia, List.getElem_append_left hia']
      rfl
    · have hge : a.size ≤ i := by omega
      have hge' : a.data.toList.length ≤ i := by rw [← byteArray_size_eq_toList_length]; exact hge
      rw [ByteArray.getElem_append_right hge, List.getElem_append_right hge']
      have hb1 : i - a.size < b.size := by rw [ByteArray.size_append] at h1'; omega
      have hb2 : i - a.data.toList.length < b.data.toList.length := by
        rw [← byteArray_size_eq_toList_length]; exact hb1
      change b.data.toList[i - a.size]'(by rw [← byteArray_size_eq_toList_length]; exact hb1) =
             b.data.toList[i - a.data.toList.length]'hb2
      congr 1

theorem byteArray_getElem_push_lt {bs : ByteArray} {b : UInt8} {i : Nat}
    (h : i < bs.size) (h' : i < (bs.push b).size) :
    (bs.push b)[i]'h' = bs[i]'h := by
  exact Array.getElem_push_lt h

theorem byteArray_getElem_push_eq (bs : ByteArray) (b : UInt8)
    (h : bs.size < (bs.push b).size) :
    (bs.push b)[bs.size]'h = b := by
  exact Array.getElem_push_eq

theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply byteArray_ext_getElem
  · rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract h1]
    simp only [Nat.zero_add]
    exact ByteArray.getElem_append_left h2

theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply byteArray_ext_getElem
  · rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract h1]
    rw [ByteArray.getElem_append_right (Nat.le_add_right a.size i)]
    simp only [Nat.add_sub_cancel_left]

theorem byteArray_extract_append_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply byteArray_ext_getElem
  · simp only [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract h1]
    have hlt : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [ByteArray.getElem_append_left hlt,
        ByteArray.getElem_append_right (Nat.le_add_right a.size i)]
    simp only [Nat.add_sub_cancel_left]

theorem byteArray_extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  apply byteArray_ext_getElem
  · rw [ByteArray.size_extract]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract h1]
    simp only [Nat.zero_add]

theorem byteOrZero_eq_get {bytes : ByteArray} {i : Nat} (h : i < bytes.size) :
    byteOrZero bytes i = bytes[i]'h := by
  unfold byteOrZero
  simp [h]

theorem byteOrZero_eq_zero {bytes : ByteArray} {i : Nat} (h : bytes.size ≤ i) :
    byteOrZero bytes i = 0 := by
  unfold byteOrZero
  have hnot : ¬ i < bytes.size := Nat.not_lt.mpr h
  simp [hnot]

theorem byteOrZero_empty (i : Nat) : byteOrZero ByteArray.empty i = 0 :=
  byteOrZero_eq_zero (by rw [byteArray_size_empty]; exact Nat.zero_le i)

theorem byteOrZero_eq_getD (bytes : ByteArray) (i : Nat) :
    byteOrZero bytes i = bytes.data.toList[i]?.getD 0 := by
  unfold byteOrZero
  have hsz : bytes.size = bytes.data.toList.length := byteArray_size_eq_toList_length bytes
  by_cases hi : i < bytes.size
  · have hi' : i < bytes.data.toList.length := hsz ▸ hi
    simp only [hi, ↓reduceDIte, List.getElem?_eq_getElem hi', Option.getD_some]
    rfl
  · have hi' : bytes.data.toList.length ≤ i := by omega
    simp only [hi, ↓reduceDIte, List.getElem?_eq_none hi', Option.getD_none]

theorem byteOrZero_mk (ls : List UInt8) (i : Nat) :
    byteOrZero ⟨ls.toArray⟩ i = ls[i]?.getD 0 := by
  rw [byteOrZero_eq_getD]

theorem byteOrZero_push_lt {bytes : ByteArray} {b : UInt8} {i : Nat} (h : i < bytes.size) :
    byteOrZero (bytes.push b) i = byteOrZero bytes i := by
  have h' : i < (bytes.push b).size := by rw [ByteArray.size_push]; omega
  rw [byteOrZero_eq_get h', byteOrZero_eq_get h, byteArray_getElem_push_lt h h']

theorem byteOrZero_push_eq (bytes : ByteArray) (b : UInt8) :
    byteOrZero (bytes.push b) bytes.size = b := by
  have h' : bytes.size < (bytes.push b).size := by rw [ByteArray.size_push]; omega
  rw [byteOrZero_eq_get h', byteArray_getElem_push_eq]

theorem byteOrZero_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    byteOrZero (a ++ b) i = byteOrZero a i := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [byteOrZero_eq_get h', byteOrZero_eq_get h, ByteArray.getElem_append_left h]

theorem byteOrZero_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) :
    byteOrZero (a ++ b) i = byteOrZero b (i - a.size) := by
  by_cases hlt : i < (a ++ b).size
  · have hb : i - a.size < b.size := by rw [ByteArray.size_append] at hlt; omega
    rw [byteOrZero_eq_get hlt, byteOrZero_eq_get hb, ByteArray.getElem_append_right h]
  · have hge : (a ++ b).size ≤ i := Nat.le_of_not_lt hlt
    have hb : b.size ≤ i - a.size := by rw [ByteArray.size_append] at hge; omega
    rw [byteOrZero_eq_zero hge, byteOrZero_eq_zero hb]

theorem byteOrZero_extract_lt {bytes : ByteArray} {s e i : Nat}
    (h : i < min e bytes.size - s) :
    byteOrZero (bytes.extract s e) i = byteOrZero bytes (s + i) := by
  have h1 : i < (bytes.extract s e).size := by rw [ByteArray.size_extract]; exact h
  have h2 : s + i < bytes.size := by omega
  rw [byteOrZero_eq_get h1, byteOrZero_eq_get h2, ByteArray.getElem_extract h1]

theorem byteOrZero_extract_ge {bytes : ByteArray} {s e i : Nat}
    (h : min e bytes.size - s ≤ i) :
    byteOrZero (bytes.extract s e) i = 0 := by
  apply byteOrZero_eq_zero
  rw [ByteArray.size_extract]
  exact h

/-! ## 2. Little-Endian Word & `pushWord64` / `pushWord32` Codec -/

/-- Little-endian natural number value of a byte list (base 256, LSB first). -/
def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Encode a `Nat` into `count` little-endian bytes. -/
def encodeLittleEndian : Nat → Nat → List UInt8
  | 0, _ => []
  | count + 1, value => value.toUInt8 :: encodeLittleEndian count (value / 256)

/-- Exact 8 little-endian bytes of a `UInt64`. -/
def word64Bytes (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- Exact 4 little-endian bytes of a `UInt32`. -/
def word32Bytes (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

theorem encodeLittleEndian_length (count value : Nat) :
    (encodeLittleEndian count value).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih => simp [encodeLittleEndian, ih]

theorem littleEndian_bound (bytes : List UInt8) : littleEndian bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
    have hb := b.toNat_lt
    simp only [littleEndian, List.foldr_cons, List.length_cons, Nat.pow_succ] at *
    omega

theorem littleEndian_encode (count value : Nat) (h : value < 256 ^ count) :
    littleEndian (encodeLittleEndian count value) = value := by
  induction count generalizing value with
  | zero =>
    have hz : value = 0 := by simpa using h
    subst value
    rfl
  | succ count ih =>
    have hsmall : value / 256 < 256 ^ count := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      simpa only [Nat.pow_succ] using h
    simp only [encodeLittleEndian, littleEndian, List.foldr_cons]
    change value.toUInt8.toNat + 256 * littleEndian (encodeLittleEndian count (value / 256)) = value
    rw [ih _ hsmall]
    exact Nat.mod_add_div _ _

private theorem nat_or_shift_eq (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq]
  by_cases hi : i < k
  · have hlow : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ k ≤ i by omega]
    have hadd : (a + b * 2 ^ k).testBit i = a.testBit i := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (k - i) :=
        Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
      obtain ⟨m, hm⟩ := heven
      have h1 : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ i).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add]
      have h2 : a.testBit i = (a / 2 ^ i).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add]
      rw [h1, h2, Nat.testBit_zero, Nat.testBit_zero, hdiv, hm, ← Nat.mul_assoc,
        Nat.mul_comm b 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hlow, Bool.or_false, hadd]
  · have hlow : a.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    have h1 : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ k).testBit (i - k) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [hlow, Bool.false_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
    simp only [show k ≤ i by omega, decide_true, Bool.true_and]
    rw [Nat.mul_comm (2 ^ k) b, h1, hdiv]

/-- Exact byte-value characterization of `word64` in `Nat`. -/
theorem word64_toNat (bytes : ByteArray) (i : Nat) :
    (word64 bytes i).toNat =
      (byteOrZero bytes i).toNat +
        256 * ((byteOrZero bytes (i + 1)).toNat +
          256 * ((byteOrZero bytes (i + 2)).toNat +
            256 * ((byteOrZero bytes (i + 3)).toNat +
              256 * ((byteOrZero bytes (i + 4)).toNat +
                256 * ((byteOrZero bytes (i + 5)).toNat +
                  256 * ((byteOrZero bytes (i + 6)).toNat +
                    256 * (byteOrZero bytes (i + 7)).toNat)))))) := by
  unfold word64
  have hb0 := (byteOrZero bytes i).toNat_lt
  have hb1 := (byteOrZero bytes (i + 1)).toNat_lt
  have hb2 := (byteOrZero bytes (i + 2)).toNat_lt
  have hb3 := (byteOrZero bytes (i + 3)).toNat_lt
  have hb4 := (byteOrZero bytes (i + 4)).toNat_lt
  have hb5 := (byteOrZero bytes (i + 5)).toNat_lt
  have hb6 := (byteOrZero bytes (i + 6)).toNat_lt
  have hb7 := (byteOrZero bytes (i + 7)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl,
    show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (40 : UInt64).toNat % 64 = 40 from rfl,
    show (48 : UInt64).toNat % 64 = 48 from rfl,
    show (56 : UInt64).toNat % 64 = 56 from rfl]
  have hs : ∀ (x sh : Nat), x < 256 → sh ≤ 56 → (x <<< sh) % 2 ^ 64 = x <<< sh :=
    fun x sh hx hsh => by
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos sh))
        (by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hs _ 8 hb1 (by omega), hs _ 16 hb2 (by omega), hs _ 24 hb3 (by omega),
      hs _ 32 hb4 (by omega), hs _ 40 hb5 (by omega), hs _ 48 hb6 (by omega),
      hs _ 56 hb7 (by omega)]
  rw [nat_or_shift_eq _ _ 8 (by omega),
      nat_or_shift_eq _ _ 16 (by omega),
      nat_or_shift_eq _ _ 24 (by omega),
      nat_or_shift_eq _ _ 32 (by omega),
      nat_or_shift_eq _ _ 40 (by omega),
      nat_or_shift_eq _ _ 48 (by omega),
      nat_or_shift_eq _ _ 56 (by omega)]
  omega

theorem word64_toNat_eq_littleEndian (bytes : ByteArray) (i : Nat) :
    (word64 bytes i).toNat =
      littleEndian [byteOrZero bytes i, byteOrZero bytes (i + 1),
        byteOrZero bytes (i + 2), byteOrZero bytes (i + 3),
        byteOrZero bytes (i + 4), byteOrZero bytes (i + 5),
        byteOrZero bytes (i + 6), byteOrZero bytes (i + 7)] := by
  rw [word64_toNat]
  simp [littleEndian]

theorem u64_shift_byte_toNat (w : UInt64) (sh : Nat) (hsh : sh < 64) :
    ((w >>> UInt64.ofNat sh).toUInt8).toNat = (w.toNat / 2 ^ sh) % 256 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have h1 : (UInt64.ofNat sh).toNat % 64 = sh := by
    simp only [UInt64.toNat_ofNat']
    have hlt64 : sh < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hsh]
  rw [h1, Nat.shiftRight_eq_div_pow]

theorem u32_shift_byte_toNat (w : UInt32) (sh : Nat) (hsh : sh < 32) :
    ((w >>> UInt32.ofNat sh).toUInt8).toNat = (w.toNat / 2 ^ sh) % 256 := by
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  have h1 : (UInt32.ofNat sh).toNat % 32 = sh := by
    simp only [UInt32.toNat_ofNat']
    have hlt32 : sh < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hsh]
  rw [h1, Nat.shiftRight_eq_div_pow]

theorem word64Bytes_length (w : UInt64) : (word64Bytes w).length = 8 := rfl
theorem word32Bytes_length (w : UInt32) : (word32Bytes w).length = 4 := rfl

theorem word64Bytes_eq_encodeLittleEndian (w : UInt64) :
    word64Bytes w = encodeLittleEndian 8 w.toNat := by
  simp only [word64Bytes, encodeLittleEndian, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; simp [UInt64.toNat_toUInt8]
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 8).toUInt8).toNat = (w.toNat / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 8 (by omega)]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 16).toUInt8).toNat = (w.toNat / 256 / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 16 (by omega), Nat.div_div_eq_div_mul]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 24).toUInt8).toNat = (w.toNat / 256 / 256 / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 24 (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 32).toUInt8).toNat =
      (w.toNat / 256 / 256 / 256 / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 32 (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 40).toUInt8).toNat =
      (w.toNat / 256 / 256 / 256 / 256 / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 40 (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 48).toUInt8).toNat =
      (w.toNat / 256 / 256 / 256 / 256 / 256 / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 48 (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt64.ofNat 56).toUInt8).toNat =
      (w.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256).toUInt8.toNat
    rw [u64_shift_byte_toNat w 56 (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul]; simp

theorem word32Bytes_eq_encodeLittleEndian (w : UInt32) :
    word32Bytes w = encodeLittleEndian 4 w.toNat := by
  simp only [word32Bytes, encodeLittleEndian, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; simp [UInt32.toNat_toUInt8]
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt32.ofNat 8).toUInt8).toNat = (w.toNat / 256).toUInt8.toNat
    rw [u32_shift_byte_toNat w 8 (by omega)]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt32.ofNat 16).toUInt8).toNat = (w.toNat / 256 / 256).toUInt8.toNat
    rw [u32_shift_byte_toNat w 16 (by omega), Nat.div_div_eq_div_mul]; simp
  · apply UInt8.toNat_inj.mp
    change ((w >>> UInt32.ofNat 24).toUInt8).toNat = (w.toNat / 256 / 256 / 256).toUInt8.toNat
    rw [u32_shift_byte_toNat w 24 (by omega), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; simp

theorem word64Bytes_injective {a b : UInt64} (h : word64Bytes a = word64Bytes b) : a = b := by
  apply UInt64.toNat_inj.mp
  have ha := littleEndian_encode 8 a.toNat a.toNat_lt
  have hb := littleEndian_encode 8 b.toNat b.toNat_lt
  rw [← word64Bytes_eq_encodeLittleEndian] at ha hb
  rw [← ha, ← hb, h]

theorem word32Bytes_injective {a b : UInt32} (h : word32Bytes a = word32Bytes b) : a = b := by
  apply UInt32.toNat_inj.mp
  have ha := littleEndian_encode 4 a.toNat a.toNat_lt
  have hb := littleEndian_encode 4 b.toNat b.toNat_lt
  rw [← word32Bytes_eq_encodeLittleEndian] at ha hb
  rw [← ha, ← hb, h]

/-- Extracting byte `k < 8` from `word64 bytes i` recovers `byteOrZero bytes (i + k)`. -/
theorem word64_byte (bytes : ByteArray) (i k : Nat) (hk : k < 8) :
    ((word64 bytes i >>> UInt64.ofNat (8 * k)).toUInt8) = byteOrZero bytes (i + k) := by
  apply UInt8.toNat_inj.mp
  rw [u64_shift_byte_toNat _ (8 * k) (by omega), word64_toNat]
  have hb0 := (byteOrZero bytes i).toNat_lt
  have hb1 := (byteOrZero bytes (i + 1)).toNat_lt
  have hb2 := (byteOrZero bytes (i + 2)).toNat_lt
  have hb3 := (byteOrZero bytes (i + 3)).toNat_lt
  have hb4 := (byteOrZero bytes (i + 4)).toNat_lt
  have hb5 := (byteOrZero bytes (i + 5)).toNat_lt
  have hb6 := (byteOrZero bytes (i + 6)).toNat_lt
  have hb7 := (byteOrZero bytes (i + 7)).toNat_lt
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero]; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem word64Bytes_word64 (bytes : ByteArray) (i : Nat) :
    word64Bytes (word64 bytes i) =
      [byteOrZero bytes i, byteOrZero bytes (i + 1),
       byteOrZero bytes (i + 2), byteOrZero bytes (i + 3),
       byteOrZero bytes (i + 4), byteOrZero bytes (i + 5),
       byteOrZero bytes (i + 6), byteOrZero bytes (i + 7)] := by
  simp only [word64Bytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using word64_byte bytes i 0 (by omega)
  · simpa using word64_byte bytes i 1 (by omega)
  · simpa using word64_byte bytes i 2 (by omega)
  · simpa using word64_byte bytes i 3 (by omega)
  · simpa using word64_byte bytes i 4 (by omega)
  · simpa using word64_byte bytes i 5 (by omega)
  · simpa using word64_byte bytes i 6 (by omega)
  · simpa using word64_byte bytes i 7 (by omega)

/-- Exact byte-wise characterization of `word64` equality. -/
theorem word64_eq_iff {a b : ByteArray} {i j : Nat} :
    word64 a i = word64 b j ↔ ∀ k < 8, byteOrZero a (i + k) = byteOrZero b (j + k) := by
  constructor
  · intro h k hk
    rw [← word64_byte a i k hk, ← word64_byte b j k hk, h]
  · intro h
    apply word64Bytes_injective
    rw [word64Bytes_word64, word64Bytes_word64]
    simp only [List.cons.injEq, and_true]
    exact ⟨by simpa using h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
           h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)⟩

theorem word64_congr {a b : ByteArray} {i j : Nat}
    (h : ∀ k < 8, byteOrZero a (i + k) = byteOrZero b (j + k)) :
    word64 a i = word64 b j :=
  word64_eq_iff.mpr h

theorem word64_of_bytes (w : UInt64) :
    word64 ⟨(word64Bytes w).toArray⟩ 0 = w := by
  apply UInt64.toNat_inj.mp
  rw [word64_toNat_eq_littleEndian]
  simp only [byteOrZero_mk, Nat.zero_add, word64Bytes, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  change littleEndian (word64Bytes w) = w.toNat
  rw [word64Bytes_eq_encodeLittleEndian]
  exact littleEndian_encode 8 w.toNat w.toNat_lt

theorem word64_zero_of_le {bytes : ByteArray} {i : Nat} (h : bytes.size ≤ i) :
    word64 bytes i = 0 := by
  apply UInt64.toNat_inj.mp
  rw [word64_toNat]
  have hz : ∀ k, byteOrZero bytes (i + k) = 0 := fun k => byteOrZero_eq_zero (by omega)
  simp [byteOrZero_eq_zero h, hz]

theorem word64_empty (i : Nat) : word64 ByteArray.empty i = 0 :=
  word64_zero_of_le (by rw [byteArray_size_empty]; exact Nat.zero_le i)

theorem word64_append_left {a b : ByteArray} {i : Nat} (h : i + 8 ≤ a.size) :
    word64 (a ++ b) i = word64 a i :=
  word64_congr fun k hk => byteOrZero_append_left (by omega)

theorem word64_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) :
    word64 (a ++ b) i = word64 b (i - a.size) :=
  word64_congr fun k hk => by
    rw [byteOrZero_append_right (by omega)]
    congr 1; omega

theorem pushWord64_toList (bytes : ByteArray) (w : UInt64) :
    (pushWord64 bytes w).data.toList = bytes.data.toList ++ word64Bytes w := by
  simp [pushWord64, word64Bytes, ByteArray.push, List.append_assoc]

theorem pushWord32_toList (bytes : ByteArray) (w : UInt32) :
    (pushWord32 bytes w).data.toList = bytes.data.toList ++ word32Bytes w := by
  simp [pushWord32, word32Bytes, ByteArray.push, List.append_assoc]

theorem pushWord64_size (bytes : ByteArray) (w : UInt64) :
    (pushWord64 bytes w).size = bytes.size + 8 := by
  rw [byteArray_size_eq_toList_length, pushWord64_toList, List.length_append,
      word64Bytes_length, ← byteArray_size_eq_toList_length]

theorem pushWord32_size (bytes : ByteArray) (w : UInt32) :
    (pushWord32 bytes w).size = bytes.size + 4 := by
  rw [byteArray_size_eq_toList_length, pushWord32_toList, List.length_append,
      word32Bytes_length, ← byteArray_size_eq_toList_length]

theorem pushWord64_eq_append (bytes : ByteArray) (w : UInt64) :
    pushWord64 bytes w = bytes ++ ⟨(word64Bytes w).toArray⟩ := by
  apply byteArray_ext_toList
  rw [pushWord64_toList, byteArray_toList_append]

theorem pushWord32_eq_append (bytes : ByteArray) (w : UInt32) :
    pushWord32 bytes w = bytes ++ ⟨(word32Bytes w).toArray⟩ := by
  apply byteArray_ext_toList
  rw [pushWord32_toList, byteArray_toList_append]

/-- Exact round-trip: `word64` at `bytes.size` after `pushWord64 bytes w` recovers `w`. -/
theorem word64_pushWord64 (bytes : ByteArray) (w : UInt64) :
    word64 (pushWord64 bytes w) bytes.size = w := by
  rw [pushWord64_eq_append, word64_append_right (Nat.le_refl _), Nat.sub_self]
  exact word64_of_bytes w

theorem word64_pushWord64_suffix (bytes tail : ByteArray) (w : UInt64) :
    word64 (pushWord64 bytes w ++ tail) bytes.size = w := by
  rw [word64_append_left (by rw [pushWord64_size]; omega)]
  exact word64_pushWord64 bytes w

theorem word64_pushWord64_lt {bytes : ByteArray} {w : UInt64} {i : Nat}
    (h : i + 8 ≤ bytes.size) :
    word64 (pushWord64 bytes w) i = word64 bytes i := by
  rw [pushWord64_eq_append]
  exact word64_append_left h

/-! ## 3. `Digest64` Byte Codec & `bytesBlock` / `pair64Block` -/

namespace Digest64

theorem beq_iff_eq (a b : Digest64) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp [BEq.beq, instBEqDigest64.beq, Bool.and_eq_true]

theorem beq_self (a : Digest64) : (a == a) = true :=
  (beq_iff_eq a a).mpr rfl

theorem bne_iff_ne (a b : Digest64) : (a != b) = true ↔ a ≠ b := by
  simp [bne, ← beq_iff_eq]

theorem bne_self (a : Digest64) : (a != a) = false := by
  simp [bne, beq_self]

theorem eq_of_bne_false {a b : Digest64} (h : (a != b) = false) : a = b := by
  simp only [bne, Bool.not_eq_false'] at h
  exact (beq_iff_eq a b).mp h

private theorem foldl_pushWord64_toList_pub (acc : ByteArray) (ws : List UInt64) :
    (ws.foldl pushWord64 acc).data.toList = acc.data.toList ++ ws.flatMap word64Bytes := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, pushWord64_toList, List.append_assoc]

theorem toBytes_toList (d : Digest64) :
    d.toBytes.data.toList =
      [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].flatMap word64Bytes := by
  unfold toBytes
  rw [foldl_pushWord64_toList_pub]
  rfl

theorem toBytes_eq_pushes (d : Digest64) :
    d.toBytes =
      pushWord64 (pushWord64 (pushWord64 (pushWord64 (pushWord64 (pushWord64
        (pushWord64 (pushWord64 ByteArray.empty d.w0) d.w1) d.w2) d.w3)
        d.w4) d.w5) d.w6) d.w7 := by
  apply byteArray_ext_toList
  rw [toBytes_toList]
  have he : ByteArray.empty.data.toList = [] := rfl
  simp only [pushWord64_toList, he, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem word64_toBytes (d : Digest64) :
    word64 d.toBytes 0 = d.w0 ∧
    word64 d.toBytes 8 = d.w1 ∧
    word64 d.toBytes 16 = d.w2 ∧
    word64 d.toBytes 24 = d.w3 ∧
    word64 d.toBytes 32 = d.w4 ∧
    word64 d.toBytes 40 = d.w5 ∧
    word64 d.toBytes 48 = d.w6 ∧
    word64 d.toBytes 56 = d.w7 := by
  rw [toBytes_eq_pushes]
  let b0 := pushWord64 ByteArray.empty d.w0
  let b1 := pushWord64 b0 d.w1
  let b2 := pushWord64 b1 d.w2
  let b3 := pushWord64 b2 d.w3
  let b4 := pushWord64 b3 d.w4
  let b5 := pushWord64 b4 d.w5
  let b6 := pushWord64 b5 d.w6
  let b7 := pushWord64 b6 d.w7
  have s0 : b0.size = 8 := by simp [b0, pushWord64_size]
  have s1 : b1.size = 16 := by simp [b1, pushWord64_size, s0]
  have s2 : b2.size = 24 := by simp [b2, pushWord64_size, s1]
  have s3 : b3.size = 32 := by simp [b3, pushWord64_size, s2]
  have s4 : b4.size = 40 := by simp [b4, pushWord64_size, s3]
  have s5 : b5.size = 48 := by simp [b5, pushWord64_size, s4]
  have s6 : b6.size = 56 := by simp [b6, pushWord64_size, s5]
  change word64 b7 0 = d.w0 ∧ word64 b7 8 = d.w1 ∧ word64 b7 16 = d.w2 ∧ word64 b7 24 = d.w3 ∧
         word64 b7 32 = d.w4 ∧ word64 b7 40 = d.w5 ∧ word64 b7 48 = d.w6 ∧ word64 b7 56 = d.w7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, word64_pushWord64_lt (by omega),
        show b5 = pushWord64 b4 d.w5 from rfl, word64_pushWord64_lt (by omega),
        show b4 = pushWord64 b3 d.w4 from rfl, word64_pushWord64_lt (by omega),
        show b3 = pushWord64 b2 d.w3 from rfl, word64_pushWord64_lt (by omega),
        show b2 = pushWord64 b1 d.w2 from rfl, word64_pushWord64_lt (by omega),
        show b1 = pushWord64 b0 d.w1 from rfl, word64_pushWord64_lt (by omega),
        show b0 = pushWord64 ByteArray.empty d.w0 from rfl,
        ← byteArray_size_empty, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, word64_pushWord64_lt (by omega),
        show b5 = pushWord64 b4 d.w5 from rfl, word64_pushWord64_lt (by omega),
        show b4 = pushWord64 b3 d.w4 from rfl, word64_pushWord64_lt (by omega),
        show b3 = pushWord64 b2 d.w3 from rfl, word64_pushWord64_lt (by omega),
        show b2 = pushWord64 b1 d.w2 from rfl, word64_pushWord64_lt (by omega),
        show b1 = pushWord64 b0 d.w1 from rfl, ← s0, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, word64_pushWord64_lt (by omega),
        show b5 = pushWord64 b4 d.w5 from rfl, word64_pushWord64_lt (by omega),
        show b4 = pushWord64 b3 d.w4 from rfl, word64_pushWord64_lt (by omega),
        show b3 = pushWord64 b2 d.w3 from rfl, word64_pushWord64_lt (by omega),
        show b2 = pushWord64 b1 d.w2 from rfl, ← s1, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, word64_pushWord64_lt (by omega),
        show b5 = pushWord64 b4 d.w5 from rfl, word64_pushWord64_lt (by omega),
        show b4 = pushWord64 b3 d.w4 from rfl, word64_pushWord64_lt (by omega),
        show b3 = pushWord64 b2 d.w3 from rfl, ← s2, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, word64_pushWord64_lt (by omega),
        show b5 = pushWord64 b4 d.w5 from rfl, word64_pushWord64_lt (by omega),
        show b4 = pushWord64 b3 d.w4 from rfl, ← s3, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, word64_pushWord64_lt (by omega),
        show b5 = pushWord64 b4 d.w5 from rfl, ← s4, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, word64_pushWord64_lt (by omega),
        show b6 = pushWord64 b5 d.w6 from rfl, ← s5, word64_pushWord64]
  · rw [show b7 = pushWord64 b6 d.w7 from rfl, ← s6, word64_pushWord64]

/-- Exact round-trip: `Digest64.ofBytes? d.toBytes = some d`. -/
theorem ofBytes?_toBytes (d : Digest64) : Digest64.ofBytes? d.toBytes = some d := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := word64_toBytes d
  unfold ofBytes?
  simp only [toBytes_size, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6, h7]

/-- `Digest64.toBytes` is injective. -/
theorem toBytes_injective {d1 d2 : Digest64} (h : d1.toBytes = d2.toBytes) : d1 = d2 := by
  have h1 := ofBytes?_toBytes d1
  have h2 := ofBytes?_toBytes d2
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Right inverse: if `ofBytes? bytes = some d`, then `d.toBytes = bytes`. -/
theorem toBytes_ofBytes? {bytes : ByteArray} {d : Digest64}
    (h : Digest64.ofBytes? bytes = some d) : d.toBytes = bytes := by
  unfold ofBytes? at h
  split at h
  · next hsz =>
    injection h with hd
    subst hd
    apply byteArray_ext_getElem
    · rw [toBytes_size, hsz]
    · intro i h1 h2
      let d' : Digest64 := ⟨word64 bytes 0, word64 bytes 8, word64 bytes 16, word64 bytes 24,
        word64 bytes 32, word64 bytes 40, word64 bytes 48, word64 bytes 56⟩
      have hboz : byteOrZero d'.toBytes i = byteOrZero bytes i := by
        obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := word64_toBytes d'
        have hi64 : i < 64 := by rw [toBytes_size] at h1; exact h1
        have hr : i % 8 < 8 := by omega
        have hcases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
                      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
        rcases hcases with hq | hq | hq | hq | hq | hq | hq | hq
        · have heq : 0 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w0 (i % 8) hr
        · have heq : 8 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w1 (i % 8) hr
        · have heq : 16 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w2 (i % 8) hr
        · have heq : 24 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w3 (i % 8) hr
        · have heq : 32 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w4 (i % 8) hr
        · have heq : 40 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w5 (i % 8) hr
        · have heq : 48 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w6 (i % 8) hr
        · have heq : 56 + i % 8 = i := by omega
          rw [← heq]; exact word64_eq_iff.mp w7 (i % 8) hr
      rw [byteOrZero_eq_get h1, byteOrZero_eq_get h2] at hboz
      exact hboz
  · cases h

theorem ofBytes?_some_iff (bytes : ByteArray) (d : Digest64) :
    Digest64.ofBytes? bytes = some d ↔ bytes = d.toBytes :=
  ⟨fun h => (toBytes_ofBytes? h).symm, fun h => h ▸ ofBytes?_toBytes d⟩

theorem ofBytes?_isSome_iff (bytes : ByteArray) :
    (Digest64.ofBytes? bytes).isSome ↔ bytes.size = 64 := by
  unfold ofBytes?
  split <;> simp_all

theorem ofBytesAt?_eq_ofBytes?_extract (bytes : ByteArray) (offset : Nat) :
    Digest64.ofBytesAt? bytes offset =
      if offset + 64 ≤ bytes.size then Digest64.ofBytes? (bytes.extract offset (offset + 64))
      else none := by
  unfold ofBytesAt? ofBytes?
  split
  · next hle =>
    have hsz : (bytes.extract offset (offset + 64)).size = 64 := by
      rw [ByteArray.size_extract]; omega
    simp only [hsz, ↓reduceIte, Option.some.injEq]
    have hw : ∀ j, j + 8 ≤ 64 → word64 (bytes.extract offset (offset + 64)) j = word64 bytes (offset + j) :=
      fun j hj => word64_congr fun k hk => by
        rw [byteOrZero_extract_lt (by omega)]
        congr 1; omega
    have hw0 : word64 (bytes.extract offset (offset + 64)) 0 = word64 bytes offset := by
      simpa [Nat.add_zero] using hw 0 (by omega)
    rw [hw0, hw 8 (by omega), hw 16 (by omega), hw 24 (by omega),
        hw 32 (by omega), hw 40 (by omega), hw 48 (by omega), hw 56 (by omega)]
  · rfl

theorem ofBytesAt?_some_iff (bytes : ByteArray) (offset : Nat) (d : Digest64) :
    Digest64.ofBytesAt? bytes offset = some d ↔
      offset + 64 ≤ bytes.size ∧ bytes.extract offset (offset + 64) = d.toBytes := by
  rw [ofBytesAt?_eq_ofBytes?_extract]
  split
  · next hle => simp [hle, ofBytes?_some_iff]
  · next hgt => simp [hgt]

/-- Outboard parsing lemma: `ofBytesAt?` at `pre.size` extracts `d` from `pre ++ d.toBytes ++ post`. -/
theorem ofBytesAt?_append (pre : ByteArray) (d : Digest64) (post : ByteArray) :
    Digest64.ofBytesAt? (pre ++ d.toBytes ++ post) pre.size = some d := by
  rw [ofBytesAt?_some_iff]
  refine ⟨?_, ?_⟩
  · simp [ByteArray.size_append, toBytes_size]
  · have hsz : pre.size + 64 = pre.size + d.toBytes.size := by rw [toBytes_size]
    rw [hsz]
    exact byteArray_extract_append_mid pre d.toBytes post

theorem ofBytesAt?_append_pair (pre : ByteArray) (left right : Digest64) (post : ByteArray) :
    Digest64.ofBytesAt? (pre ++ (left.toBytes ++ right.toBytes) ++ post) pre.size = some left ∧
    Digest64.ofBytesAt? (pre ++ (left.toBytes ++ right.toBytes) ++ post) (pre.size + 64) = some right := by
  constructor
  · have heq : pre ++ (left.toBytes ++ right.toBytes) ++ post =
        pre ++ left.toBytes ++ (right.toBytes ++ post) := by
      simp [byteArray_append_assoc]
    rw [heq]
    exact ofBytesAt?_append pre left (right.toBytes ++ post)
  · have heq : pre ++ (left.toBytes ++ right.toBytes) ++ post =
        (pre ++ left.toBytes) ++ right.toBytes ++ post := by
      simp [byteArray_append_assoc]
    have hsz : pre.size + 64 = (pre ++ left.toBytes).size := by
      rw [ByteArray.size_append, toBytes_size]
    rw [heq, hsz]
    exact ofBytesAt?_append (pre ++ left.toBytes) right post

end Digest64

/-- Byte-level congruence for `bytesBlock`. -/
theorem bytesBlock_congr {a b : ByteArray} {i j : Nat}
    (h : ∀ k < 128, byteOrZero a (i + k) = byteOrZero b (j + k)) :
    bytesBlock a i = bytesBlock b j := by
  unfold bytesBlock
  have hw : ∀ off, off + 8 ≤ 128 → word64 a (i + off) = word64 b (j + off) :=
    fun off hoff => word64_congr fun k hk => by
      have := h (off + k) (by omega)
      simpa [Nat.add_assoc] using this
  have h0 : word64 a i = word64 b j := by simpa using hw 0 (by omega)
  rw [h0, hw 8 (by omega), hw 16 (by omega), hw 24 (by omega),
      hw 32 (by omega), hw 40 (by omega), hw 48 (by omega), hw 56 (by omega),
      hw 64 (by omega), hw 72 (by omega), hw 80 (by omega), hw 88 (by omega),
      hw 96 (by omega), hw 104 (by omega), hw 112 (by omega), hw 120 (by omega)]

/-- Extracting a slice of `bytes` agrees with `bytesBlock` on any full 128-byte block within the slice. -/
theorem bytesBlock_eq_of_extract (bytes : ByteArray) (start len off : Nat)
    (hoff : off + 128 ≤ len) (hle : start + len ≤ bytes.size) :
    bytesBlock (bytes.extract start (start + len)) off = bytesBlock bytes (start + off) := by
  apply bytesBlock_congr
  intro k hk
  rw [byteOrZero_extract_lt (by omega)]
  congr 1; omega

/-- Extracting a suffix slice `[start, bytes.size)` agrees with `bytesBlock` at all offsets. -/
theorem bytesBlock_eq_of_extract_suffix (bytes : ByteArray) (start off : Nat) :
    bytesBlock (bytes.extract start bytes.size) off = bytesBlock bytes (start + off) := by
  apply bytesBlock_congr
  intro k hk
  by_cases hlt : off + k < bytes.size - start
  · rw [byteOrZero_extract_lt (by omega)]
    congr 1; omega
  · rw [byteOrZero_extract_ge (by omega), byteOrZero_eq_zero (by omega)]

theorem bytesBlock_zero_of_le {bytes : ByteArray} {off : Nat} (h : bytes.size ≤ off) :
    bytesBlock bytes off = Block.zero := by
  unfold bytesBlock Block.zero
  have hw : ∀ d, word64 bytes (off + d) = 0 := fun d => word64_zero_of_le (by omega)
  rw [word64_zero_of_le h, hw 8, hw 16, hw 24, hw 32, hw 40, hw 48, hw 56,
      hw 64, hw 72, hw 80, hw 88, hw 96, hw 104, hw 112, hw 120]

theorem bytesBlock_append_left {a b : ByteArray} {off : Nat} (h : off + 128 ≤ a.size) :
    bytesBlock (a ++ b) off = bytesBlock a off :=
  bytesBlock_congr fun k hk => byteOrZero_append_left (by omega)

theorem bytesBlock_append_right {a b : ByteArray} {off : Nat} (h : a.size ≤ off) :
    bytesBlock (a ++ b) off = bytesBlock b (off - a.size) :=
  bytesBlock_congr fun k hk => by
    rw [byteOrZero_append_right (by omega)]
    congr 1; omega

/-- Exact 128-byte block equivalence: reading `left.toBytes ++ right.toBytes` at offset 0
equals `pair64Block left right` for ALL `(left, right : Digest64)`. -/
theorem pair64Block_eq_bytesBlock (left right : Digest64) :
    bytesBlock (left.toBytes ++ right.toBytes) 0 = pair64Block left right := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ := Digest64.word64_toBytes left
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := Digest64.word64_toBytes right
  have hlsz : left.toBytes.size = 64 := left.toBytes_size
  unfold bytesBlock pair64Block
  simp only [Nat.zero_add]
  have hL : ∀ j, j + 8 ≤ 64 → word64 (left.toBytes ++ right.toBytes) j = word64 left.toBytes j :=
    fun j hj => word64_append_left (by omega)
  have hR : ∀ j, 64 ≤ j → word64 (left.toBytes ++ right.toBytes) j = word64 right.toBytes (j - 64) :=
    fun j hj => by simpa [hlsz] using word64_append_right (a := left.toBytes) (b := right.toBytes) (by omega)
  rw [hL 0 (by omega), hL 8 (by omega), hL 16 (by omega), hL 24 (by omega),
      hL 32 (by omega), hL 40 (by omega), hL 48 (by omega), hL 56 (by omega),
      hR 64 (by omega), hR 72 (by omega), hR 80 (by omega), hR 88 (by omega),
      hR 96 (by omega), hR 104 (by omega), hR 112 (by omega), hR 120 (by omega)]
  simp only [l0, l1, l2, l3, l4, l5, l6, l7, r0, r1, r2, r3, r4, r5, r6, r7]

/-! ## 4. Compression Core: `rotR64`, `sigmaBlock`, Framing & `addCounter` -/

/-- Exact `BitVec` right-rotation specification for `rotR64` (`0 < n < 64`). -/
theorem rotR64_toBitVec (x n : UInt64) (hpos : 0 < n.toNat) (hlt : n.toNat < 64) :
    (rotR64 x n).toBitVec = x.toBitVec.rotateRight n.toNat := by
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hle64 : n ≤ (64 : UInt64) := UInt64.le_iff_toNat_le.mpr (by rw [h64]; omega)
  have hsub : ((64 : UInt64) - n).toNat = 64 - n.toNat := by
    rw [UInt64.toNat_sub_of_le (64 : UInt64) n hle64, h64]
  have hmod1 : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hlt
  have hmod2 : (64 - n.toNat) % 64 = 64 - n.toNat := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.rotateRight_def, UInt64.toNat_toBitVec]
  unfold rotR64
  simp only [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    UInt64.toNat_toBitVec, hsub, hmod1, hmod2]

/-- Bit-level specification of `rotR64`: bit `i < 64` of `rotR64 x n` is bit `(i + n) % 64` of `x`. -/
theorem rotR64_getLsbD (x n : UInt64) (hpos : 0 < n.toNat) (hlt : n.toNat < 64)
    (i : Nat) (hi : i < 64) :
    (rotR64 x n).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + n.toNat) % 64) := by
  rw [rotR64_toBitVec x n hpos hlt, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hlt]
  by_cases hlt' : i < 64 - n.toNat
  · simp only [hlt', ↓reduceIte]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [hlt', ↓reduceIte, hi, decide_true, Bool.true_and]
    congr 1
    have : i + n.toNat = (i - (64 - n.toNat)) + 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Shift-and-mask bit-level specification `((rotR64 x n).toNat >>> i) &&& 1` for `0 < n < 64`, `i < 64`. -/
theorem rotR64_bit (x n : UInt64) (hpos : 0 < n.toNat) (hlt : n.toNat < 64)
    (i : Nat) (hi : i < 64) :
    ((rotR64 x n).toNat >>> i) &&& 1 = (x.toNat >>> ((i + n.toNat) % 64)) &&& 1 := by
  have hlsb := rotR64_getLsbD x n hpos hlt i hi
  have h1 : (rotR64 x n).toBitVec.getLsbD i = (rotR64 x n).toNat.testBit i := rfl
  have h2 : x.toBitVec.getLsbD ((i + n.toNat) % 64) = x.toNat.testBit ((i + n.toNat) % 64) := rfl
  rw [h1, h2] at hlsb
  simp only [Nat.testBit, Nat.and_one_is_mod] at hlsb ⊢
  have hm1 : ((rotR64 x n).toNat >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm2 : (x.toNat >>> ((i + n.toNat) % 64)) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : ((rotR64 x n).toNat >>> i) % 2 == 1 <;> simp_all <;> omega

/-- List of the 16 message words in a `Block`. -/
def Block.toList (m : Block) : List UInt64 :=
  [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
   m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]

/-- Indexed access to word `i : Fin 16` of a `Block`. -/
def Block.get (m : Block) : Fin 16 → UInt64
  | ⟨0, _⟩ => m.m0   | ⟨1, _⟩ => m.m1   | ⟨2, _⟩ => m.m2   | ⟨3, _⟩ => m.m3
  | ⟨4, _⟩ => m.m4   | ⟨5, _⟩ => m.m5   | ⟨6, _⟩ => m.m6   | ⟨7, _⟩ => m.m7
  | ⟨8, _⟩ => m.m8   | ⟨9, _⟩ => m.m9   | ⟨10, _⟩ => m.m10 | ⟨11, _⟩ => m.m11
  | ⟨12, _⟩ => m.m12 | ⟨13, _⟩ => m.m13 | ⟨14, _⟩ => m.m14 | ⟨15, _⟩ => m.m15
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Build a `Block` from a function `Fin 16 → UInt64`. -/
def Block.ofFn (f : Fin 16 → UInt64) : Block :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7,
   f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

private theorem fin16_elim {P : Fin 16 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ i : Fin 16, P i
  | ⟨0, _⟩ => h0   | ⟨1, _⟩ => h1   | ⟨2, _⟩ => h2   | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4   | ⟨5, _⟩ => h5   | ⟨6, _⟩ => h6   | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8   | ⟨9, _⟩ => h9   | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11
  | ⟨12, _⟩ => h12 | ⟨13, _⟩ => h13 | ⟨14, _⟩ => h14 | ⟨15, _⟩ => h15
  | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem Block.get_ofFn (f : Fin 16 → UInt64) : ∀ i : Fin 16, (Block.ofFn f).get i = f i
  | ⟨0, _⟩ => rfl  | ⟨1, _⟩ => rfl  | ⟨2, _⟩ => rfl  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl  | ⟨5, _⟩ => rfl  | ⟨6, _⟩ => rfl  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl  | ⟨9, _⟩ => rfl  | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl | ⟨13, _⟩ => rfl | ⟨14, _⟩ => rfl | ⟨15, _⟩ => rfl
  | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem Block.ext_get {a b : Block} (h : ∀ i : Fin 16, a.get i = b.get i) : a = b := by
  cases a; cases b
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  have h12 := h 12; have h13 := h 13; have h14 := h 14; have h15 := h 15
  simp only [Block.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

/-- RFC 7693 §2.7 `SIGMA[r mod 10]` index schedule as a `Fin 16` list table. -/
def sigmaTable : Fin 10 → List (Fin 16)
  | ⟨0, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | ⟨1, _⟩ => [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
  | ⟨2, _⟩ => [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]
  | ⟨3, _⟩ => [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]
  | ⟨4, _⟩ => [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]
  | ⟨5, _⟩ => [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]
  | ⟨6, _⟩ => [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
  | ⟨7, _⟩ => [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
  | ⟨8, _⟩ => [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]
  | ⟨9, _⟩ => [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]

/-- Explicit inverse `SIGMA⁻¹[r mod 10]` index table. -/
def sigmaInvTable : Fin 10 → List (Fin 16)
  | ⟨0, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | ⟨1, _⟩ => [10, 8, 11, 15, 2, 14, 7, 13, 3, 4, 1, 12, 9, 6, 0, 5]
  | ⟨2, _⟩ => [3, 13, 5, 10, 15, 4, 11, 12, 1, 14, 8, 0, 2, 7, 9, 6]
  | ⟨3, _⟩ => [13, 3, 8, 2, 12, 10, 9, 0, 15, 1, 11, 6, 5, 4, 7, 14]
  | ⟨4, _⟩ => [1, 9, 4, 14, 5, 2, 12, 3, 13, 0, 6, 10, 11, 15, 8, 7]
  | ⟨5, _⟩ => [4, 14, 0, 7, 8, 11, 2, 10, 6, 15, 3, 5, 1, 9, 13, 12]
  | ⟨6, _⟩ => [8, 2, 13, 11, 6, 1, 10, 9, 14, 12, 7, 15, 0, 5, 4, 3]
  | ⟨7, _⟩ => [9, 5, 14, 6, 11, 8, 13, 2, 12, 7, 15, 1, 4, 0, 3, 10]
  | ⟨8, _⟩ => [6, 12, 9, 5, 13, 15, 0, 11, 7, 3, 14, 4, 8, 10, 2, 1]
  | ⟨9, _⟩ => [15, 6, 1, 12, 3, 7, 5, 4, 2, 10, 0, 9, 13, 14, 11, 8]

def sigmaIdx (r : Nat) (i : Fin 16) : Fin 16 :=
  (sigmaTable ⟨r % 10, Nat.mod_lt r (by decide)⟩)[i.val]?.getD 0

def sigmaInvIdx (r : Nat) (i : Fin 16) : Fin 16 :=
  (sigmaInvTable ⟨r % 10, Nat.mod_lt r (by decide)⟩)[i.val]?.getD 0

/-- Explicit inverse of `sigmaBlock r`. -/
def sigmaBlockInv (r : Nat) (m : Block) : Block :=
  Block.ofFn (fun i => m.get (sigmaInvIdx r i))

theorem sigmaBlock_mod10 (r : Nat) (m : Block) :
    sigmaBlock (r % 10) m = sigmaBlock r m := by
  unfold sigmaBlock
  rw [Nat.mod_mod]

/-- Exact periodicity: `sigmaBlock (r + 10) = sigmaBlock r` for all `r : Nat`. -/
theorem sigmaBlock_periodic (r : Nat) (m : Block) :
    sigmaBlock (r + 10) m = sigmaBlock r m := by
  unfold sigmaBlock
  rw [Nat.add_mod_right]

private theorem sigmaIdx_left_inv_fin :
    ∀ (r : Fin 10) (i : Fin 16),
      (sigmaInvTable r)[((sigmaTable r)[i.val]?.getD 0).val]?.getD 0 = i := by
  decide

private theorem sigmaIdx_right_inv_fin :
    ∀ (r : Fin 10) (i : Fin 16),
      (sigmaTable r)[((sigmaInvTable r)[i.val]?.getD 0).val]?.getD 0 = i := by
  decide

theorem sigmaIdx_left_inv (r : Nat) (i : Fin 16) :
    sigmaInvIdx r (sigmaIdx r i) = i :=
  sigmaIdx_left_inv_fin ⟨r % 10, Nat.mod_lt r (by decide)⟩ i

theorem sigmaIdx_right_inv (r : Nat) (i : Fin 16) :
    sigmaIdx r (sigmaInvIdx r i) = i :=
  sigmaIdx_right_inv_fin ⟨r % 10, Nat.mod_lt r (by decide)⟩ i

theorem sigmaIdx_injective (r : Nat) {i j : Fin 16} (h : sigmaIdx r i = sigmaIdx r j) :
    i = j := by
  have := congrArg (sigmaInvIdx r) h
  rwa [sigmaIdx_left_inv, sigmaIdx_left_inv] at this

theorem sigmaIdx_surjective (r : Nat) (j : Fin 16) : ∃ i : Fin 16, sigmaIdx r i = j :=
  ⟨sigmaInvIdx r j, sigmaIdx_right_inv r j⟩

private theorem sigmaTable_perm_fin :
    ∀ (r : Fin 10), (sigmaTable r).Perm (List.finRange 16) := by
  decide

theorem sigmaBlock_get (r : Nat) (m : Block) : ∀ i : Fin 16,
    (sigmaBlock r m).get i = m.get (sigmaIdx r i) := by
  have hlt : r % 10 < 10 := Nat.mod_lt r (by decide)
  have hcases : r % 10 = 0 ∨ r % 10 = 1 ∨ r % 10 = 2 ∨ r % 10 = 3 ∨ r % 10 = 4 ∨
                r % 10 = 5 ∨ r % 10 = 6 ∨ r % 10 = 7 ∨ r % 10 = 8 ∨ r % 10 = 9 := by omega
  unfold sigmaBlock sigmaIdx
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
    simp only [h] <;>
    exact fun
      | ⟨0, _⟩ => rfl  | ⟨1, _⟩ => rfl  | ⟨2, _⟩ => rfl  | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl  | ⟨5, _⟩ => rfl  | ⟨6, _⟩ => rfl  | ⟨7, _⟩ => rfl
      | ⟨8, _⟩ => rfl  | ⟨9, _⟩ => rfl  | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
      | ⟨12, _⟩ => rfl | ⟨13, _⟩ => rfl | ⟨14, _⟩ => rfl | ⟨15, _⟩ => rfl
      | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem sigmaBlock_toList_eq_map (r : Nat) (m : Block) :
    (sigmaBlock r m).toList = (sigmaTable ⟨r % 10, Nat.mod_lt r (by decide)⟩).map m.get := by
  have hlt : r % 10 < 10 := Nat.mod_lt r (by decide)
  have hcases : r % 10 = 0 ∨ r % 10 = 1 ∨ r % 10 = 2 ∨ r % 10 = 3 ∨ r % 10 = 4 ∨
                r % 10 = 5 ∨ r % 10 = 6 ∨ r % 10 = 7 ∨ r % 10 = 8 ∨ r % 10 = 9 := by omega
  unfold sigmaBlock Block.toList
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
    simp [h, sigmaTable, Block.get]

/-- For every round `r`, `sigmaBlock r m` is an exact permutation of the 16 words of `m`. -/
theorem sigmaBlock_toList_perm (r : Nat) (m : Block) :
    (sigmaBlock r m).toList.Perm m.toList := by
  rw [sigmaBlock_toList_eq_map]
  have hm : m.toList = (List.finRange 16).map m.get := by
    simp [Block.toList, List.finRange, Block.get]
  rw [hm]
  exact (sigmaTable_perm_fin ⟨r % 10, Nat.mod_lt r (by decide)⟩).map m.get

theorem sigmaBlockInv_sigmaBlock (r : Nat) (m : Block) :
    sigmaBlockInv r (sigmaBlock r m) = m := by
  apply Block.ext_get
  intro i
  unfold sigmaBlockInv
  rw [Block.get_ofFn, sigmaBlock_get, sigmaIdx_right_inv]

theorem sigmaBlock_sigmaBlockInv (r : Nat) (m : Block) :
    sigmaBlock r (sigmaBlockInv r m) = m := by
  apply Block.ext_get
  intro i
  rw [sigmaBlock_get]
  unfold sigmaBlockInv
  rw [Block.get_ofFn, sigmaIdx_left_inv]

theorem sigmaBlock_injective (r : Nat) {m1 m2 : Block}
    (h : sigmaBlock r m1 = sigmaBlock r m2) : m1 = m2 := by
  have := congrArg (sigmaBlockInv r) h
  rwa [sigmaBlockInv_sigmaBlock, sigmaBlockInv_sigmaBlock] at this

theorem sigmaBlock_surjective (r : Nat) (m' : Block) : ∃ m, sigmaBlock r m = m' :=
  ⟨sigmaBlockInv r m', sigmaBlock_sigmaBlockInv r m'⟩

/-! ### Framing lemmas for `mix`, `roundCol`, `roundDiag`, `roundsFrom`, `initCompressState`, `finalizeCompress` -/

/-- Exact quarter-round `G` framing specification. -/
theorem mix_spec (a b c d x y : UInt64) :
    let a1 := a + b + x
    let d1 := rotR64 (d ^^^ a1) 32
    let c1 := c + d1
    let b1 := rotR64 (b ^^^ c1) 24
    let a2 := a1 + b1 + y
    let d2 := rotR64 (d1 ^^^ a2) 16
    let c2 := c1 + d2
    let b2 := rotR64 (b1 ^^^ c2) 63
    mix a b c d x y = (a2, b2, c2, d2) := rfl

/-- Column half-round framing: each of the four columns is independently updated by `mix`. -/
theorem roundCol_framing (s : State) (pm : Block) :
    let s' := roundCol s pm
    (s'.v0, s'.v4, s'.v8, s'.v12) = mix s.v0 s.v4 s.v8 s.v12 pm.m0 pm.m1 ∧
    (s'.v1, s'.v5, s'.v9, s'.v13) = mix s.v1 s.v5 s.v9 s.v13 pm.m2 pm.m3 ∧
    (s'.v2, s'.v6, s'.v10, s'.v14) = mix s.v2 s.v6 s.v10 s.v14 pm.m4 pm.m5 ∧
    (s'.v3, s'.v7, s'.v11, s'.v15) = mix s.v3 s.v7 s.v11 s.v15 pm.m6 pm.m7 := by
  unfold roundCol
  simp

/-- Diagonal half-round framing: each of the four diagonals is independently updated by `mix`. -/
theorem roundDiag_framing (s : State) (pm : Block) :
    let s' := roundDiag s pm
    (s'.v0, s'.v5, s'.v10, s'.v15) = mix s.v0 s.v5 s.v10 s.v15 pm.m8 pm.m9 ∧
    (s'.v1, s'.v6, s'.v11, s'.v12) = mix s.v1 s.v6 s.v11 s.v12 pm.m10 pm.m11 ∧
    (s'.v2, s'.v7, s'.v8, s'.v13) = mix s.v2 s.v7 s.v8 s.v13 pm.m12 pm.m13 ∧
    (s'.v3, s'.v4, s'.v9, s'.v14) = mix s.v3 s.v4 s.v9 s.v14 pm.m14 pm.m15 := by
  unfold roundDiag
  simp

theorem round_periodic (r : Nat) (s : State) (m : Block) :
    round (r + 10) s m = round r s m := by
  unfold round
  rw [sigmaBlock_periodic]

theorem roundsFrom_zero (r : Nat) (s : State) (m : Block) :
    roundsFrom r 0 s m = s := rfl

theorem roundsFrom_succ (r k : Nat) (s : State) (m : Block) :
    roundsFrom r (k + 1) s m = roundsFrom (r + 1) k (round r s m) m := rfl

theorem roundsFrom_add (r k1 k2 : Nat) (s : State) (m : Block) :
    roundsFrom r (k1 + k2) s m = roundsFrom (r + k1) k2 (roundsFrom r k1 s m) m := by
  induction k1 generalizing r s with
  | zero => simp [roundsFrom]
  | succ k1 ih =>
    rw [show (k1 + 1) + k2 = (k1 + k2) + 1 by omega, roundsFrom, roundsFrom, ih,
        show r + 1 + k1 = r + (k1 + 1) by omega]

theorem initCompressState_framing (h : Digest64) (tLo tHi : UInt64) (isLast : Bool) :
    let v := initCompressState h tLo tHi isLast
    v.v0 = h.w0 ∧ v.v1 = h.w1 ∧ v.v2 = h.w2 ∧ v.v3 = h.w3 ∧
    v.v4 = h.w4 ∧ v.v5 = h.w5 ∧ v.v6 = h.w6 ∧ v.v7 = h.w7 ∧
    v.v8 = iv.w0 ∧ v.v9 = iv.w1 ∧ v.v10 = iv.w2 ∧ v.v11 = iv.w3 ∧
    v.v12 = iv.w4 ^^^ tLo ∧ v.v13 = iv.w5 ^^^ tHi ∧
    v.v14 = iv.w6 ^^^ (if isLast then 0xffffffffffffffff else 0) ∧
    v.v15 = iv.w7 := by
  simp [initCompressState]

private theorem xor_left_cancel_u64 {c a b : UInt64} (h : c ^^^ a = c ^^^ b) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  have hb : c.toBitVec ^^^ a.toBitVec = c.toBitVec ^^^ b.toBitVec := by
    simpa [UInt64.toBitVec_xor] using congrArg UInt64.toBitVec h
  have := congrArg (c.toBitVec ^^^ ·) hb
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this

theorem initCompressState_injective {h1 h2 : Digest64} {tLo1 tLo2 tHi1 tHi2 : UInt64}
    {f1 f2 : Bool}
    (heq : initCompressState h1 tLo1 tHi1 f1 = initCompressState h2 tLo2 tHi2 f2) :
    h1 = h2 ∧ tLo1 = tLo2 ∧ tHi1 = tHi2 ∧ f1 = f2 := by
  unfold initCompressState at heq
  cases h1; cases h2
  simp only [State.mk.injEq] at heq
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _, _, _, htlo, hthi, hf, _⟩ := heq
  refine ⟨?_, xor_left_cancel_u64 htlo, xor_left_cancel_u64 hthi, ?_⟩
  · subst h0 h1 h2 h3 h4 h5 h6 h7; rfl
  · have hff := xor_left_cancel_u64 hf
    cases f1 <;> cases f2 <;> simp_all

theorem finalizeCompress_framing (h : Digest64) (v : State) :
    let out := finalizeCompress h v
    out.w0 = h.w0 ^^^ v.v0 ^^^ v.v8 ∧ out.w1 = h.w1 ^^^ v.v1 ^^^ v.v9 ∧
    out.w2 = h.w2 ^^^ v.v2 ^^^ v.v10 ∧ out.w3 = h.w3 ^^^ v.v3 ^^^ v.v11 ∧
    out.w4 = h.w4 ^^^ v.v4 ^^^ v.v12 ∧ out.w5 = h.w5 ^^^ v.v5 ^^^ v.v13 ∧
    out.w6 = h.w6 ^^^ v.v6 ^^^ v.v14 ∧ out.w7 = h.w7 ^^^ v.v7 ^^^ v.v15 := by
  simp [finalizeCompress]

/-! ### Exact 128-bit arithmetic for `addCounter` -/

/-- Exact 128-bit modular counter arithmetic for `addCounter`. -/
theorem addCounter_toNat (tLo tHi delta : UInt64) :
    let (tLo', tHi') := addCounter tLo tHi delta
    tLo'.toNat + 2 ^ 64 * tHi'.toNat =
      (tLo.toNat + 2 ^ 64 * tHi.toNat + delta.toNat) % 2 ^ 128 := by
  unfold addCounter
  dsimp only
  have hLo : tLo.toNat < 2 ^ 64 := tLo.toNat_lt
  have hHi : tHi.toNat < 2 ^ 64 := tHi.toNat_lt
  have hD : delta.toNat < 2 ^ 64 := delta.toNat_lt
  have hpow : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  by_cases hwrap : tLo.toNat + delta.toNat < 2 ^ 64
  · have hsum : (tLo + delta).toNat = tLo.toNat + delta.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hwrap]
    have hnotlt : ¬ (tLo + delta < tLo) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    simp only [hnotlt, ↓reduceIte, hsum]
    have hlt128 : tLo.toNat + 2 ^ 64 * tHi.toNat + delta.toNat < 2 ^ 128 := by
      have : 2 ^ 64 * tHi.toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt128]; omega
  · have hsum : (tLo + delta).toNat = tLo.toNat + delta.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add]
      have hge : 2 ^ 64 ≤ tLo.toNat + delta.toNat := by omega
      have hlt2 : tLo.toNat + delta.toNat < 2 ^ 64 + 2 ^ 64 := by omega
      rw [show tLo.toNat + delta.toNat = (tLo.toNat + delta.toNat - 2 ^ 64) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hlt : tLo + delta < tLo :=
      UInt64.lt_iff_toNat_lt.mpr (by omega)
    simp only [hlt, ↓reduceIte, hsum]
    by_cases hhiWrap : tHi.toNat + 1 < 2 ^ 64
    · have hhi : (tHi + 1).toNat = tHi.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hhiWrap]
      rw [hhi]
      have hlt128 : tLo.toNat + 2 ^ 64 * tHi.toNat + delta.toNat < 2 ^ 128 := by
        have : 2 ^ 64 * (tHi.toNat + 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt128, Nat.mul_add, Nat.mul_one]
      have hge : 2 ^ 64 ≤ tLo.toNat + delta.toNat := by omega
      generalize (2 ^ 64 : Nat) = M at hge ⊢
      omega
    · have hhiMax : tHi.toNat = 2 ^ 64 - 1 := by omega
      have hhi0 : (tHi + 1).toNat = 0 := by
        rw [UInt64.toNat_add, hhiMax]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1]
      rw [hhi0, Nat.mul_zero, Nat.add_zero, hhiMax]
      have heq : tLo.toNat + 2 ^ 64 * (2 ^ 64 - 1) + delta.toNat =
          (tLo.toNat + delta.toNat - 2 ^ 64) + 2 ^ 128 := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- No-overflow corollary of `addCounter_toNat`. -/
theorem addCounter_no_overflow (tLo tHi delta : UInt64)
    (h : tLo.toNat + 2 ^ 64 * tHi.toNat + delta.toNat < 2 ^ 128) :
    let (tLo', tHi') := addCounter tLo tHi delta
    tLo'.toNat + 2 ^ 64 * tHi'.toNat = tLo.toNat + 2 ^ 64 * tHi.toNat + delta.toNat := by
  have hmod := addCounter_toNat tLo tHi delta
  dsimp only at hmod ⊢
  rw [hmod, Nat.mod_eq_of_lt h]

theorem addCounter_zero (tLo tHi : UInt64) : addCounter tLo tHi 0 = (tLo, tHi) := by
  unfold addCounter
  dsimp only
  have hadd : tLo + 0 = tLo := by apply UInt64.toNat_inj.mp; simp
  have hlt : ¬ (tLo < tLo) := by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega
  rw [hadd, ite_eq_right hlt]

/-! ## 5. RFC 7693 Parameter Block Injectivity (`initState`) -/

private theorem p0_injective {o1 o2 k1 k2 : UInt8}
    (h : ((0x01010000 : UInt64) ||| (k1.toUInt64 <<< 8) ||| o1.toUInt64) =
         ((0x01010000 : UInt64) ||| (k2.toUInt64 <<< 8) ||| o2.toUInt64)) :
    o1 = o2 ∧ k1 = k2 := by
  have hnat := congrArg UInt64.toNat h
  have ho1 := o1.toNat_lt
  have ho2 := o2.toNat_lt
  have hk1 := k1.toNat_lt
  have hk2 := k2.toNat_lt
  have heval : ∀ (o k : UInt8),
      ((0x01010000 : UInt64) ||| (k.toUInt64 <<< 8) ||| o.toUInt64).toNat =
      o.toNat + 256 * k.toNat + 0x01010000 := by
    intro o k
    have ho := o.toNat_lt
    have hk := k.toNat_lt
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      show (8 : UInt64).toNat % 64 = 8 from rfl,
      show (0x01010000 : UInt64).toNat = 0x01010000 from rfl]
    have hs : (k.toNat <<< 8) % 2 ^ 64 = k.toNat <<< 8 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [hs]
    have h1 : (0x01010000 : Nat) ||| (k.toNat <<< 8) = (k.toNat <<< 8) ||| (0x0101 <<< 16) := by
      rw [Nat.or_comm]; rfl
    rw [h1, nat_or_shift_eq (k.toNat <<< 8) 0x0101 16 (by rw [Nat.shiftLeft_eq]; omega)]
    rw [Nat.or_comm, show k.toNat <<< 8 + 0x0101 * 2 ^ 16 = (k.toNat + 0x0101 * 256) <<< 8 by
      rw [Nat.shiftLeft_eq]; omega]
    rw [nat_or_shift_eq o.toNat (k.toNat + 0x0101 * 256) 8 (by omega)]
    omega
  rw [heval o1 k1, heval o2 k2] at hnat
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩

/-- Word-by-word injectivity of RFC 7693 `initState` across `(outLen, keyLen, salt, personal)`
(zero-padded up to 16 bytes for both `salt` and `personal`). -/
theorem initState_injective {o1 o2 k1 k2 : UInt8} {s1 s2 p1 p2 : ByteArray}
    (heq : initState o1 k1 s1 p1 = initState o2 k2 s2 p2) :
    o1 = o2 ∧ k1 = k2 ∧
    (∀ i < 16, byteOrZero s1 i = byteOrZero s2 i) ∧
    (∀ i < 16, byteOrZero p1 i = byteOrZero p2 i) := by
  unfold initState at heq
  simp only [Digest64.mk.injEq] at heq
  obtain ⟨hw0, _, _, _, hw4, hw5, hw6, hw7⟩ := heq
  obtain ⟨ho, hk⟩ := p0_injective (xor_left_cancel_u64 hw0)
  have hs0 := word64_eq_iff.mp (xor_left_cancel_u64 hw4)
  have hs8 := word64_eq_iff.mp (xor_left_cancel_u64 hw5)
  have hp0 := word64_eq_iff.mp (xor_left_cancel_u64 hw6)
  have hp8 := word64_eq_iff.mp (xor_left_cancel_u64 hw7)
  refine ⟨ho, hk, ?_, ?_⟩
  · intro i hi
    by_cases h8 : i < 8
    · simpa using hs0 i h8
    · have := hs8 (i - 8) (by omega)
      simpa [show 8 + (i - 8) = i by omega] using this
  · intro i hi
    by_cases h8 : i < 8
    · simpa using hp0 i h8
    · have := hp8 (i - 8) (by omega)
      simpa [show 8 + (i - 8) = i by omega] using this

/-- Exact `ByteArray` injectivity of `initState` whenever `salt` and `personal` have matching
lengths `≤ 16` (in particular, all 16-byte `salt` and `DomainTag.personal` values). -/
theorem initState_injective_of_size_eq {o1 o2 k1 k2 : UInt8} {s1 s2 p1 p2 : ByteArray}
    (hs1 : s1.size ≤ 16) (hssz : s1.size = s2.size)
    (hp1 : p1.size ≤ 16) (hpsz : p1.size = p2.size)
    (heq : initState o1 k1 s1 p1 = initState o2 k2 s2 p2) :
    o1 = o2 ∧ k1 = k2 ∧ s1 = s2 ∧ p1 = p2 := by
  obtain ⟨ho, hk, hs, hp⟩ := initState_injective heq
  refine ⟨ho, hk, ?_, ?_⟩
  · apply byteArray_ext_getElem hssz
    intro i ha hb
    have h := hs i (by omega)
    rwa [byteOrZero_eq_get ha, byteOrZero_eq_get hb] at h
  · apply byteArray_ext_getElem hpsz
    intro i ha hb
    have h := hp i (by omega)
    rwa [byteOrZero_eq_get ha, byteOrZero_eq_get hb] at h

theorem initState512_injective_of_size_eq {s1 s2 p1 p2 : ByteArray}
    (hs1 : s1.size ≤ 16) (hssz : s1.size = s2.size)
    (hp1 : p1.size ≤ 16) (hpsz : p1.size = p2.size)
    (heq : initState512 s1 p1 = initState512 s2 p2) :
    s1 = s2 ∧ p1 = p2 := by
  obtain ⟨_, _, hs, hp⟩ := initState_injective_of_size_eq hs1 hssz hp1 hpsz heq
  exact ⟨hs, hp⟩

/-! ## 6. Block Chaining & Relational `HashReads` Specification -/

theorem chainBlocks_zero (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64) (startIdx : Nat) :
    chainBlocks h blockAt tLo tHi startIdx 0 = (h, tLo, tHi) := rfl

theorem chainBlocks_succ (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64)
    (startIdx n : Nat) :
    chainBlocks h blockAt tLo tHi startIdx (n + 1) =
      let (tLo', tHi') := addCounter tLo tHi 128
      chainBlocks (compress h (blockAt startIdx) tLo' tHi' false)
        blockAt tLo' tHi' (startIdx + 1) n := rfl

/-- Splitting / composition of `chainBlocks` across `n + m` non-final blocks. -/
theorem chainBlocks_add (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64)
    (startIdx n m : Nat) :
    chainBlocks h blockAt tLo tHi startIdx (n + m) =
      let (h1, tLo1, tHi1) := chainBlocks h blockAt tLo tHi startIdx n
      chainBlocks h1 blockAt tLo1 tHi1 (startIdx + n) m := by
  induction n generalizing h tLo tHi startIdx with
  | zero => simp [chainBlocks]
  | succ n ih =>
    rw [show (n + 1) + m = (n + m) + 1 by omega, chainBlocks_succ, chainBlocks_succ]
    dsimp only
    rw [ih, show startIdx + 1 + n = startIdx + (n + 1) by omega]

/-- Congruence: `chainBlocks` depends only on `blockAt (startIdx + i)` for `i < n`. -/
theorem chainBlocks_congr (h : Digest64) {b1 b2 : Nat → Block} (tLo tHi : UInt64)
    (startIdx n : Nat) (heq : ∀ i < n, b1 (startIdx + i) = b2 (startIdx + i)) :
    chainBlocks h b1 tLo tHi startIdx n = chainBlocks h b2 tLo tHi startIdx n := by
  induction n generalizing h tLo tHi startIdx with
  | zero => rfl
  | succ n ih =>
    simp only [chainBlocks_succ]
    have h0 : b1 startIdx = b2 startIdx := by simpa using heq 0 (by omega)
    rw [h0]
    exact ih _ _ _ (startIdx + 1) fun i hi => by
      have := heq (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem chainBlocks_shift (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64)
    (k startIdx n : Nat) :
    chainBlocks h (fun i => blockAt (k + i)) tLo tHi startIdx n =
      chainBlocks h blockAt tLo tHi (k + startIdx) n := by
  induction n generalizing h tLo tHi startIdx with
  | zero => rfl
  | succ n ih =>
    simp only [chainBlocks_succ]
    rw [ih, show k + (startIdx + 1) = k + startIdx + 1 by omega]

/-- Exact 128-bit counter invariant across `n` chained non-final blocks. -/
theorem chainBlocks_counter (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64)
    (startIdx n : Nat) :
    let (_, tLo', tHi') := chainBlocks h blockAt tLo tHi startIdx n
    tLo'.toNat + 2 ^ 64 * tHi'.toNat =
      (tLo.toNat + 2 ^ 64 * tHi.toNat + 128 * n) % 2 ^ 128 := by
  induction n generalizing h tLo tHi startIdx with
  | zero =>
    simp only [chainBlocks, Nat.mul_zero, Nat.add_zero]
    have hlt : tLo.toNat + 2 ^ 64 * tHi.toNat < 2 ^ 128 := by
      have h1 := tLo.toNat_lt
      have h2 := tHi.toNat_lt
      have : 2 ^ 64 * tHi.toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact (Nat.mod_eq_of_lt hlt).symm
  | succ n ih =>
    simp only [chainBlocks_succ]
    have hstep := addCounter_toNat tLo tHi 128
    dsimp only at hstep
    have hih := ih (compress h (blockAt startIdx) (addCounter tLo tHi 128).1
      (addCounter tLo tHi 128).2 false) (addCounter tLo tHi 128).1
      (addCounter tLo tHi 128).2 (startIdx + 1)
    dsimp only at hih ⊢
    rw [hih, hstep, Nat.mod_add_mod]
    have h128 : (128 : UInt64).toNat = 128 := rfl
    rw [h128]
    congr 1; omega

theorem chainBlocks_counter_no_overflow (h : Digest64) (blockAt : Nat → Block)
    (tLo tHi : UInt64) (startIdx n : Nat)
    (hno : tLo.toNat + 2 ^ 64 * tHi.toNat + 128 * n < 2 ^ 128) :
    let (_, tLo', tHi') := chainBlocks h blockAt tLo tHi startIdx n
    tLo'.toNat + 2 ^ 64 * tHi'.toNat = tLo.toNat + 2 ^ 64 * tHi.toNat + 128 * n := by
  have hm := chainBlocks_counter h blockAt tLo tHi startIdx n
  dsimp only at hm ⊢
  rw [hm, Nat.mod_eq_of_lt hno]

/-- Relational block-chaining specification (`BlockChainSpec`) for RFC 7693 `BLAKE2b`,
mirroring `Blake3/Pure/Proofs.lean`'s `ChunkReads`:
* `empty`: empty message (`len = 0`) compresses `Block.zero` once with `isLast = true` and counter unchanged.
* `last`: final block of `1 ≤ len ≤ 128` bytes compresses `blockAt idx` with `t += len` and `isLast = true`.
* `step`: message of `len > 128` bytes compresses `blockAt idx` with `t += 128`, `isLast = false`,
  and continues with `idx + 1` and `len - 128`. -/
inductive HashReads (blockAt : Nat → Block) :
    Digest64 → UInt64 → UInt64 → Nat → Nat → Digest64 → Prop where
  | empty (h : Digest64) (tLo tHi : UInt64) (idx : Nat) :
      HashReads blockAt h tLo tHi idx 0 (compress h Block.zero tLo tHi true)
  | last (h : Digest64) (tLo tHi : UInt64) (idx len : Nat)
      (hpos : 0 < len) (hle : len ≤ 128) :
      HashReads blockAt h tLo tHi idx len
        (compress h (blockAt idx) (addCounter tLo tHi len.toUInt64).1
          (addCounter tLo tHi len.toUInt64).2 true)
  | step (h : Digest64) (tLo tHi : UInt64) (idx len : Nat) (out : Digest64)
      (hgt : 128 < len)
      (rest :
        HashReads blockAt
          (compress h (blockAt idx) (addCounter tLo tHi 128).1 (addCounter tLo tHi 128).2 false)
          (addCounter tLo tHi 128).1 (addCounter tLo tHi 128).2 (idx + 1) (len - 128) out) :
      HashReads blockAt h tLo tHi idx len out

/-- Alias emphasizing RFC 7693 block-chaining semantics. -/
abbrev BlockChainSpec := HashReads

theorem hashBlocksFrom_zero (h : Digest64) (tLo tHi : UInt64) (blockAt : Nat → Block) :
    hashBlocksFrom h tLo tHi 0 blockAt = compress h Block.zero tLo tHi true := by
  simp [hashBlocksFrom]

theorem hashBlocksFrom_single (h : Digest64) (tLo tHi : UInt64) (len : Nat)
    (blockAt : Nat → Block) (hpos : 0 < len) (hle : len ≤ 128) :
    hashBlocksFrom h tLo tHi len blockAt =
      compress h (blockAt 0) (addCounter tLo tHi len.toUInt64).1
        (addCounter tLo tHi len.toUInt64).2 true := by
  have hne : len ≠ 0 := by omega
  have hfull : (len - 1) / 128 = 0 := by omega
  unfold hashBlocksFrom
  simp only [hne, ↓reduceIte, hfull, Nat.mul_zero, Nat.sub_zero, chainBlocks]

theorem hashBlocksFrom_step (h : Digest64) (tLo tHi : UInt64) (len : Nat)
    (blockAt : Nat → Block) (hgt : 128 < len) :
    hashBlocksFrom h tLo tHi len blockAt =
      let (tLo', tHi') := addCounter tLo tHi 128
      hashBlocksFrom (compress h (blockAt 0) tLo' tHi' false) tLo' tHi' (len - 128)
        (fun i => blockAt (i + 1)) := by
  have hne1 : len ≠ 0 := by omega
  have hne2 : len - 128 ≠ 0 := by omega
  have hfull : (len - 1) / 128 = (len - 128 - 1) / 128 + 1 := by omega
  have hfin : len - 128 * ((len - 128 - 1) / 128 + 1) =
      (len - 128) - 128 * ((len - 128 - 1) / 128) := by omega
  unfold hashBlocksFrom
  simp only [hne1, hne2, ↓reduceIte, hfull, hfin]
  rw [chainBlocks_succ]
  dsimp only
  let tLo' := (addCounter tLo tHi 128).1
  let tHi' := (addCounter tLo tHi 128).2
  let h1 := compress h (blockAt 0) tLo' tHi' false
  let k := (len - 128 - 1) / 128
  have hsh := chainBlocks_shift h1 blockAt tLo' tHi' 1 0 k
  have hfun : (fun i => blockAt (1 + i)) = (fun i => blockAt (i + 1)) := by
    funext i; exact congrArg blockAt (Nat.add_comm 1 i)
  rw [Nat.add_zero, hfun] at hsh
  change
    (let (hPre, tLoPre, tHiPre) := chainBlocks h1 blockAt tLo' tHi' 1 k
     let (tLoF, tHiF) := addCounter tLoPre tHiPre (len - 128 - 128 * k).toUInt64
     compress hPre (blockAt (k + 1)) tLoF tHiF true) =
    (let (hPre, tLoPre, tHiPre) := chainBlocks h1 (fun i => blockAt (i + 1)) tLo' tHi' 0 k
     let (tLoF, tHiF) := addCounter tLoPre tHiPre (len - 128 - 128 * k).toUInt64
     compress hPre (blockAt (k + 1)) tLoF tHiF true)
  rw [hsh]

theorem hashBlocksFrom_reads_at (blockAt : Nat → Block) (h : Digest64) (tLo tHi : UInt64)
    (idx len : Nat) :
    HashReads blockAt h tLo tHi idx len
      (hashBlocksFrom h tLo tHi len (fun i => blockAt (idx + i))) := by
  by_cases h0 : len = 0
  · subst h0
    rw [hashBlocksFrom_zero]
    exact .empty h tLo tHi idx
  · by_cases hle : len ≤ 128
    · rw [hashBlocksFrom_single h tLo tHi len _ (by omega) hle]
      simpa [Nat.add_zero] using HashReads.last (blockAt := blockAt) h tLo tHi idx len (by omega) hle
    · have hgt : 128 < len := by omega
      rw [hashBlocksFrom_step h tLo tHi len _ hgt]
      apply HashReads.step h tLo tHi idx len _ hgt
      dsimp only
      have hfun : (fun i => blockAt (idx + (i + 1))) = (fun i => blockAt (idx + 1 + i)) := by
        funext i; exact congrArg blockAt (by omega)
      rw [Nat.add_zero, hfun]
      exact hashBlocksFrom_reads_at blockAt _ _ _ (idx + 1) (len - 128)
termination_by len
decreasing_by omega

theorem hashBlocksFrom_reads (h : Digest64) (tLo tHi : UInt64) (totalLen : Nat)
    (blockAt : Nat → Block) :
    HashReads blockAt h tLo tHi 0 totalLen (hashBlocksFrom h tLo tHi totalLen blockAt) := by
  simpa using hashBlocksFrom_reads_at blockAt h tLo tHi 0 totalLen

theorem HashReads.complete {blockAt : Nat → Block} {h : Digest64} {tLo tHi : UInt64}
    {idx len : Nat} {out : Digest64} (hr : HashReads blockAt h tLo tHi idx len out) :
    hashBlocksFrom h tLo tHi len (fun i => blockAt (idx + i)) = out := by
  induction hr with
  | empty h tLo tHi idx => exact hashBlocksFrom_zero _ _ _ _
  | last h tLo tHi idx len hpos hle =>
    rw [hashBlocksFrom_single h tLo tHi len _ hpos hle, Nat.add_zero]
  | step h tLo tHi idx len out hgt rest ih =>
    rw [hashBlocksFrom_step h tLo tHi len _ hgt]
    dsimp only
    have hfun : (fun i => blockAt (idx + (i + 1))) = (fun i => blockAt (idx + 1 + i)) := by
      funext i; exact congrArg blockAt (by omega)
    rw [Nat.add_zero, hfun]
    exact ih

/-- Exact biconditional between `hashBlocksFrom` and relational `HashReads`. -/
theorem hashBlocksFrom_iff (h : Digest64) (tLo tHi : UInt64) (totalLen : Nat)
    (blockAt : Nat → Block) (out : Digest64) :
    hashBlocksFrom h tLo tHi totalLen blockAt = out ↔
      HashReads blockAt h tLo tHi 0 totalLen out :=
  ⟨fun heq => heq ▸ hashBlocksFrom_reads h tLo tHi totalLen blockAt,
   fun hr => by simpa using hr.complete⟩

theorem HashReads.unique {blockAt : Nat → Block} {h : Digest64} {tLo tHi : UInt64}
    {idx len : Nat} {out1 out2 : Digest64}
    (hr1 : HashReads blockAt h tLo tHi idx len out1)
    (hr2 : HashReads blockAt h tLo tHi idx len out2) : out1 = out2 :=
  hr1.complete.symm.trans hr2.complete

/-- Framing theorem for `HashReads` (parity with `Blake3.Pure.ChunkReads.framing`):
every non-empty `HashReads` processes `numFull = (len - 1) / 128` full 128-byte blocks
and finishes with final block `blockAt (idx + numFull)` and exact 128-bit counter
`(tLo + 2^64 * tHi + len) % 2^128`. -/
theorem HashReads.framing {blockAt : Nat → Block} {h : Digest64} {tLo tHi : UInt64}
    {idx len : Nat} {out : Digest64} (hr : HashReads blockAt h tLo tHi idx len out) :
    (len = 0 ∧ out = compress h Block.zero tLo tHi true) ∨
    (0 < len ∧
      let numFull := (len - 1) / 128
      let finalLen := len - 128 * numFull
      let (hPre, tLoPre, tHiPre) := chainBlocks h blockAt tLo tHi idx numFull
      let (tLoF, tHiF) := addCounter tLoPre tHiPre finalLen.toUInt64
      0 < finalLen ∧ finalLen ≤ 128 ∧
      tLoF.toNat + 2 ^ 64 * tHiF.toNat =
        (tLo.toNat + 2 ^ 64 * tHi.toNat + len) % 2 ^ 128 ∧
      out = compress hPre (blockAt (idx + numFull)) tLoF tHiF true) := by
  have hcomp := hr.complete
  by_cases h0 : len = 0
  · subst h0
    left
    rw [hashBlocksFrom_zero] at hcomp
    exact ⟨rfl, hcomp.symm⟩
  · right
    have hpos : 0 < len := by omega
    refine ⟨hpos, ?_⟩
    dsimp only
    let numFull := (len - 1) / 128
    let finalLen := len - 128 * numFull
    have hfinPos : 0 < finalLen := by omega
    have hfinLe : finalLen ≤ 128 := by omega
    have hsh := chainBlocks_shift h blockAt tLo tHi idx 0 numFull
    rw [Nat.add_zero] at hsh
    unfold hashBlocksFrom at hcomp
    simp only [h0, ↓reduceIte] at hcomp
    change
      (let (hPre, tLoPre, tHiPre) := chainBlocks h (fun i => blockAt (idx + i)) tLo tHi 0 numFull
       let (tLoF, tHiF) := addCounter tLoPre tHiPre finalLen.toUInt64
       compress hPre (blockAt (idx + numFull)) tLoF tHiF true) = out at hcomp
    rw [hsh] at hcomp
    have hcnt := chainBlocks_counter h blockAt tLo tHi idx numFull
    dsimp only at hcnt
    have hadd := addCounter_toNat
      (chainBlocks h blockAt tLo tHi idx numFull).2.1
      (chainBlocks h blockAt tLo tHi idx numFull).2.2
      finalLen.toUInt64
    dsimp only at hadd
    have hfin64 : finalLen.toUInt64.toNat = finalLen := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    change
      0 < finalLen ∧ finalLen ≤ 128 ∧
      (addCounter (chainBlocks h blockAt tLo tHi idx numFull).2.1
        (chainBlocks h blockAt tLo tHi idx numFull).2.2 finalLen.toUInt64).1.toNat +
      2 ^ 64 * (addCounter (chainBlocks h blockAt tLo tHi idx numFull).2.1
        (chainBlocks h blockAt tLo tHi idx numFull).2.2 finalLen.toUInt64).2.toNat =
        (tLo.toNat + 2 ^ 64 * tHi.toNat + len) % 2 ^ 128 ∧
      out = compress (chainBlocks h blockAt tLo tHi idx numFull).1 (blockAt (idx + numFull))
        (addCounter (chainBlocks h blockAt tLo tHi idx numFull).2.1
          (chainBlocks h blockAt tLo tHi idx numFull).2.2 finalLen.toUInt64).1
        (addCounter (chainBlocks h blockAt tLo tHi idx numFull).2.1
          (chainBlocks h blockAt tLo tHi idx numFull).2.2 finalLen.toUInt64).2 true
    rw [hadd, hcnt, hfin64, Nat.mod_add_mod,
        show tLo.toNat + 2 ^ 64 * tHi.toNat + 128 * numFull + finalLen =
             tLo.toNat + 2 ^ 64 * tHi.toNat + len by omega]
    exact ⟨hfinPos, hfinLe, rfl, hcomp.symm⟩

/-! ### High-level relational characterizations (`hashWithInit`, `hashWithSaltPersonal`,
`hashKeyedWithSaltPersonal`, `hashChecked`, and `hashPair64WithSaltPersonal`) -/

theorem hashWithInit_iff (h : Digest64) (bytes : ByteArray) (out : Digest64) :
    hashWithInit h bytes = out ↔
      HashReads (fun i => bytesBlock bytes (128 * i)) h 0 0 0 bytes.size out :=
  hashBlocksFrom_iff h 0 0 bytes.size _ out

theorem hashWithSaltPersonal_iff (salt personal bytes : ByteArray) (out : Digest64) :
    hashWithSaltPersonal salt personal bytes = out ↔
      HashReads (fun i => bytesBlock bytes (128 * i)) (initState512 salt personal) 0 0 0 bytes.size out :=
  hashWithInit_iff _ bytes out

theorem hashKeyedWithSaltPersonal_iff (key salt personal bytes : ByteArray) (out : Digest64) :
    hashKeyedWithSaltPersonal key salt personal bytes = out ↔
      (key.size = 0 ∧
        HashReads (fun i => bytesBlock bytes (128 * i)) (initState512 salt personal) 0 0 0 bytes.size out) ∨
      (key.size ≠ 0 ∧ bytes.size = 0 ∧
        out = compress (initState 64 key.size.toUInt8 salt personal) (bytesBlock key 0) 128 0 true) ∨
      (key.size ≠ 0 ∧ bytes.size ≠ 0 ∧
        HashReads (fun i => bytesBlock bytes (128 * i))
          (compress (initState 64 key.size.toUInt8 salt personal) (bytesBlock key 0) 128 0 false)
          128 0 0 bytes.size out) := by
  unfold hashKeyedWithSaltPersonal
  by_cases hk : key.size = 0
  · simp [hk, hashWithSaltPersonal_iff]
  · by_cases hb : bytes.size = 0
    · simp [hk, hb, eq_comm]
    · simp [hk, hb, hashBlocksFrom_iff]

/-- Exact characterization of `hashChecked` success, output bytes, and `outLen` truncation. -/
theorem hashChecked_ok_iff (outLen : UInt8) (key salt personal bytes out : ByteArray) :
    hashChecked outLen key salt personal bytes = .ok out ↔
      1 ≤ outLen.toNat ∧ outLen.toNat ≤ 64 ∧
      key.size ≤ 64 ∧ salt.size ≤ 16 ∧ personal.size ≤ 16 ∧
      out = (if key.size = 0 then
               hashWithInit (initState outLen 0 salt personal) bytes
             else
               let h0 := initState outLen key.size.toUInt8 salt personal
               let keyBlock := bytesBlock key 0
               if bytes.size = 0 then
                 compress h0 keyBlock 128 0 true
               else
                 let h1 := compress h0 keyBlock 128 0 false
                 hashBlocksFrom h1 128 0 bytes.size (fun i => bytesBlock bytes (128 * i))).toBytes.extract 0 outLen.toNat := by
  unfold hashChecked
  by_cases ho0 : outLen = 0
  · subst ho0
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    constructor
    · intro h; cases h
    · intro ⟨hlo, _⟩; simp at hlo
  · by_cases ho64 : outLen > 64
    · have hgt : 64 < outLen.toNat := UInt8.lt_iff_toNat_lt.mp ho64
      simp only [ho64, decide_true, Bool.or_true, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind]
      constructor
      · intro h; cases h
      · intro ⟨_, hhi, _⟩; omega
    · have hlo : 1 ≤ outLen.toNat := by
        have hne : outLen.toNat ≠ 0 := fun hz => ho0 (UInt8.toNat_inj.mp hz)
        omega
      have hhi : outLen.toNat ≤ 64 := by
        have hnot : ¬ 64 < outLen.toNat := fun hlt => ho64 (UInt8.lt_iff_toNat_lt.mpr hlt)
        omega
      simp only [ho0, ho64, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : key.size > 64
      · simp only [hk, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        constructor
        · intro h; cases h
        · intro ⟨_, _, hkle, _⟩; omega
      · simp only [hk, ↓reduceIte]
        by_cases hs : salt.size > 16
        · simp only [hs, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          constructor
          · intro h; cases h
          · intro ⟨_, _, _, hsle, _⟩; omega
        · simp only [hs, ↓reduceIte]
          by_cases hp : personal.size > 16
          · simp only [hp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
            constructor
            · intro h; cases h
            · intro ⟨_, _, _, _, hple, _⟩; omega
          · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
            constructor
            · intro heq
              exact ⟨hlo, hhi, by omega, by omega, by omega, heq.symm⟩
            · intro ⟨_, _, _, _, _, heq⟩
              exact heq.symm

/-- Every successful `hashChecked` returns exact `outLen.toNat` bytes. -/
theorem hashChecked_size {outLen : UInt8} {key salt personal bytes out : ByteArray}
    (h : hashChecked outLen key salt personal bytes = .ok out) :
    out.size = outLen.toNat := by
  obtain ⟨_, hle, _, _, _, rfl⟩ := (hashChecked_ok_iff outLen key salt personal bytes out).mp h
  rw [ByteArray.size_extract, Digest64.toBytes_size]
  omega

/-- At `outLen = 64` with valid bounds, `hashChecked` returns `(hashKeyedWithSaltPersonal ...).toBytes`. -/
theorem hashChecked_outLen64_eq_hashKeyedWithSaltPersonal
    {key salt personal bytes : ByteArray}
    (hk : key.size ≤ 64) (hs : salt.size ≤ 16) (hp : personal.size ≤ 16) :
    hashChecked 64 key salt personal bytes =
      .ok (hashKeyedWithSaltPersonal key salt personal bytes).toBytes := by
  rw [hashChecked_ok_iff]
  refine ⟨by decide, by decide, hk, hs, hp, ?_⟩
  have h64 : (64 : UInt8).toNat = 64 := rfl
  rw [h64]
  have hself : ∀ d : Digest64, d.toBytes.extract 0 64 = d.toBytes := fun d => by
    have hsz := d.toBytes_size
    rw [← hsz]
    exact byteArray_extract_self d.toBytes
  rw [hself]
  rfl

/-- Single-block 2-to-1 Merkle compression `hashPair64WithInit` equals `hashWithInit` on
the 128-byte concatenation `left.toBytes ++ right.toBytes` for ALL `(h, left, right)`. -/
theorem hashPair64WithInit_eq_hashWithInit (h left right : Digest64) :
    hashPair64WithInit h left right = hashWithInit h (left.toBytes ++ right.toBytes) := by
  unfold hashPair64WithInit hashWithInit
  have hsz : (left.toBytes ++ right.toBytes).size = 128 := by
    rw [ByteArray.size_append, Digest64.toBytes_size, Digest64.toBytes_size]
  rw [hsz, hashBlocksFrom_single h 0 0 128 _ (by decide) (by decide)]
  simp only [Nat.mul_zero, pair64Block_eq_bytesBlock]
  have hadd : addCounter 0 0 (128 : Nat).toUInt64 = (128, 0) := by decide
  rw [hadd]

/-- Single-block 2-to-1 compression `hashPair64WithSaltPersonal` equals
`hashWithSaltPersonal salt personal (left.toBytes ++ right.toBytes)` for ALL `(left, right : Digest64)`. -/
theorem hashPair64WithSaltPersonal_eq_hashWithSaltPersonal (salt personal : ByteArray)
    (left right : Digest64) :
    hashPair64WithSaltPersonal salt personal left right =
      hashWithSaltPersonal salt personal (left.toBytes ++ right.toBytes) :=
  hashPair64WithInit_eq_hashWithInit (initState512 salt personal) left right

end Cryptix.CertiBlake2b
