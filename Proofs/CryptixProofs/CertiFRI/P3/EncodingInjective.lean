import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Cryptix.CertiFRI.P3.DomainSep

/-!
# The byte encodings of the BLAKE3 hashers and challenger

The executable hashers and challenger of `Cryptix.CertiFRI.P3` hash bytes. This file
proves what the bytes are and which of them determine the values they encode.

## What is hashed

* `bytesBlock_rowBytes`, `bytesBlock_ext3RowBytes`, `bytesBlock_pairBytes`:
  the blocks the hashers feed to BLAKE3 are the blocks of `Hashers.rowBytes`,
  `Hashers.ext3RowBytes` and of the 64 bytes of two digests. So
  `baseHasherSep_hashRows`, `ext3HasherSep_hashRows`, `baseHasherSep_compress`
  and `blake3Transcript_eq`: every call the `v6` hashers and challenger make is
  one keyed BLAKE3 evaluation `keyedDigest` of one `DomainSep.KeyedInput`.
* `HashCall.input_injective`: the keyed inputs of leaf rows, of pairs of
  digests and of transcripts are pairwise distinct and determine the call.
  A byte-level random oracle on keyed inputs therefore answers distinct calls
  independently.

## Injectivity

* (a) rows: `leafInput_rowBytes_injective`, `leafInput_ext3RowBytes_injective`,
  with the lengths `rowBytes_size` and `ext3RowBytes_size`, from
  `DomainSep.rowBytes_injective` and `DomainSep.ext3RowBytes_injective`;
  elements: `pushBytes_injective`, `Goldilocks.ofCanonical?_val`.
* (b) pairs of digests: `DomainSep.pairBytes_injective` and
  `DomainSep.nodeInput_injective`, with `pairBytes_size`.
* (c) leaves and inner nodes: `DomainSep.leafInput_ne_nodeInput` for the
  keyed hashers. Without keys they collide: `rowBytes_zero_eq_pairBytes`
  exhibits a row of eight elements with the same 64 bytes as two digests.
* (d) transcript observations: `obs3Bytes_injective` for one observation,
  whose three kinds have the widths 8, 24 and 32; `observeAll3_eq` and
  `obs3ListBytes_injective` for a list, given the sequence of kinds.

## What the encodings do not separate

* `baseHasherSep_flatten3`: a row of cubic-extension elements and the row of
  its base coordinates have the same leaf hash. The leaf encoding does not
  record whether a row was of base or of extension elements.
* `obs3ListBytes_base_ext_eq_digest`: the transcript does not delimit its
  values, so a list of observations is determined by its bytes only once the
  sequence of kinds is known, as it is for a verifier whose transcript shape is
  fixed by what it has already absorbed.
-/

namespace Cryptix.CertiFRI.P3

namespace Goldilocks

theorem ofCanonical?_eq_some_iff {w : UInt64} {a : Goldilocks} :
    ofCanonical? w = some a ↔ a.val = w := by
  unfold ofCanonical?
  split
  · next h =>
    constructor
    · intro he
      cases he
      rfl
    · intro he
      subst he
      rfl
  · next h =>
    simp only [reduceCtorEq, false_iff]
    intro he
    exact h (he ▸ a.canonical)

theorem ofCanonical?_val (a : Goldilocks) : ofCanonical? a.val = some a :=
  ofCanonical?_eq_some_iff.mpr rfl

theorem ofCanonical?_eq_none_iff {w : UInt64} : ofCanonical? w = none ↔ order ≤ w.toNat := by
  unfold ofCanonical?
  split
  · next h =>
    simp only [reduceCtorEq, false_iff, Nat.not_le]
    exact UInt64.lt_iff_toNat_lt.mp h
  · next h =>
    simp only [true_iff]
    have := mt UInt64.lt_iff_toNat_lt.mpr h
    exact Nat.le_of_not_lt this

end Goldilocks

namespace Encoding

/-- Byte `t` of a machine word, least significant first. -/
def byteAt (w : UInt64) (t : Nat) : UInt8 := (w >>> (8 * t).toUInt64).toUInt8

/-- The eight bytes `Goldilocks.pushBytes` appends for an element. -/
def elemBytes (a : Goldilocks) : List UInt8 :=
  let w := a.val
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
    (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

theorem pushBytes_toList (bytes : ByteArray) (a : Goldilocks) :
    (a.pushBytes bytes).data.toList = bytes.data.toList ++ elemBytes a := by
  simp [Goldilocks.pushBytes, elemBytes, ByteArray.push, List.append_assoc]

theorem foldl_pushBytes_toList (acc : ByteArray) (xs : List Goldilocks) :
    (xs.foldl Goldilocks.pushBytes acc).data.toList =
      acc.data.toList ++ xs.flatMap elemBytes := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, pushBytes_toList, List.append_assoc]

theorem rowBytes_toList (row : Array Goldilocks) :
    (Hashers.rowBytes row).data.toList = row.toList.flatMap elemBytes := by
  simp only [Hashers.rowBytes, ← Array.foldl_toList, foldl_pushBytes_toList]
  rfl

theorem elemBytes_length (a : Goldilocks) : (elemBytes a).length = 8 := rfl

theorem getD_flatMap_elemBytes (xs : List Goldilocks) (j : Nat) :
    (xs.flatMap elemBytes).getD j 0 =
      byteAt ((xs.getD (j / 8) Goldilocks.zero).val) (j % 8) := by
  induction xs generalizing j with
  | nil =>
    simp only [List.flatMap_nil, List.getD_nil]
    simp [byteAt, Goldilocks.zero, Goldilocks.ofUInt64]
  | cons a xs ih =>
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge j 8 with h | h
    · rw [List.getD_append _ _ _ _ (by rw [elemBytes_length]; exact h)]
      have h8 : j / 8 = 0 := Nat.div_eq_of_lt h
      rw [h8, Nat.mod_eq_of_lt h]
      simp only [List.getD_cons_zero]
      interval_cases j <;> rfl
    · rw [List.getD_append_right _ _ _ _ (by rw [elemBytes_length]; exact h), elemBytes_length,
        ih]
      have h1 : j / 8 = (j - 8) / 8 + 1 := by omega
      have h2 : j % 8 = (j - 8) % 8 := by omega
      rw [h1, h2, List.getD_cons_succ]

theorem byteAt_toNat (w : UInt64) (t : Nat) (ht : t < 8) :
    (byteAt w t).toNat = w.toNat / 2 ^ (8 * t) % 2 ^ 8 := by
  unfold byteAt
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have : (8 * t).toUInt64.toNat % 64 = 8 * t := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  rw [this]

private theorem testBit_byteAt (w : UInt64) (t i : Nat) (ht : t < 8) :
    (byteAt w t).toNat.testBit i = (decide (i < 8) && w.toNat.testBit (8 * t + i)) := by
  rw [byteAt_toNat w t ht, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Four consecutive bytes of a word, least significant first, read back as a
32-bit word: the half of the word they come from. -/
theorem word32_of_bytes (w : UInt64) (h : Nat) (hh : h < 2) :
    (byteAt w (4 * h)).toUInt32 ||| ((byteAt w (4 * h + 1)).toUInt32 <<< 8) |||
      ((byteAt w (4 * h + 2)).toUInt32 <<< 16) ||| ((byteAt w (4 * h + 3)).toUInt32 <<< 24)
      = (w >>> (32 * h).toUInt64).toUInt32 := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hs : (32 * h).toUInt64.toNat % 64 = 32 * h := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt64.toNat_shiftRight, UInt64.toNat_toUInt32, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow,
    UInt32.reduceToNat, Nat.reduceMod, hs,
    testBit_byteAt w _ _ (show 4 * h < 8 by omega),
    testBit_byteAt w _ _ (show 4 * h + 1 < 8 by omega),
    testBit_byteAt w _ _ (show 4 * h + 2 < 8 by omega),
    testBit_byteAt w _ _ (show 4 * h + 3 < 8 by omega)]
  rcases Nat.lt_or_ge i 8 with h0 | h0
  · simp [h0, show i < 32 by omega, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega,
      show ¬ 24 ≤ i by omega, show 8 * (4 * h) + i = i + 32 * h by omega]
  rcases Nat.lt_or_ge i 16 with h1 | h1
  · simp [h0, show i < 32 by omega, show ¬ i < 8 by omega, show i - 8 < 8 by omega,
      show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
      show 8 * (4 * h + 1) + (i - 8) = i + 32 * h by omega]
  rcases Nat.lt_or_ge i 24 with h2 | h2
  · simp [h0, h1, show i < 32 by omega, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show i - 16 < 8 by omega, show ¬ 24 ≤ i by omega,
      show 8 * (4 * h + 2) + (i - 16) = i + 32 * h by omega]
  rcases Nat.lt_or_ge i 32 with h3 | h3
  · simp [h0, h1, h2, h3, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show ¬ i - 16 < 8 by omega, show i - 24 < 8 by omega,
      show 8 * (4 * h + 3) + (i - 24) = i + 32 * h by omega]
  · simp [show ¬ i < 32 by omega, show ¬ i < 8 by omega]

theorem byteOrZero_eq_getD (bytes : ByteArray) (j : Nat) :
    LittleEndian.byteOrZero bytes j = bytes.data.toList.getD j 0 := by
  unfold LittleEndian.byteOrZero
  rw [List.getD_eq_getElem?_getD]
  split
  · next h =>
    have h' : j < bytes.data.toList.length := by simpa using h
    rw [List.getElem?_eq_getElem h']
    simp [ByteArray.getElem_eq_getElem_data]
  · next h =>
    have h' : bytes.data.toList.length ≤ j := by simp at h ⊢; omega
    rw [List.getElem?_eq_none h']
    rfl

theorem wordOrZero_eq (row : Array Goldilocks) (e : Nat) :
    Hashers.wordOrZero row e = (row.toList.getD e Goldilocks.zero).val := by
  unfold Hashers.wordOrZero
  rw [List.getD_eq_getElem?_getD]
  split
  · next h =>
    rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · next h =>
    rw [List.getElem?_eq_none (by simp at h ⊢; omega)]
    rfl

/-- Byte `j` of the bytes of a row, zero past the end, is byte `j % 8` of
element `j / 8`. -/
theorem byteOrZero_rowBytes (row : Array Goldilocks) (j : Nat) :
    LittleEndian.byteOrZero (Hashers.rowBytes row) j =
      byteAt (Hashers.wordOrZero row (j / 8)) (j % 8) := by
  rw [byteOrZero_eq_getD, rowBytes_toList, getD_flatMap_elemBytes, wordOrZero_eq]

theorem word32_rowBytes (row : Array Goldilocks) (e h : Nat) (hh : h < 2) :
    LittleEndian.word32 (Hashers.rowBytes row) (8 * e + 4 * h) =
      (Hashers.wordOrZero row e >>> (32 * h).toUInt64).toUInt32 := by
  unfold LittleEndian.word32
  simp only [byteOrZero_rowBytes]
  have d0 : (8 * e + 4 * h) / 8 = e := by omega
  have d1 : (8 * e + 4 * h + 1) / 8 = e := by omega
  have d2 : (8 * e + 4 * h + 2) / 8 = e := by omega
  have d3 : (8 * e + 4 * h + 3) / 8 = e := by omega
  have m0 : (8 * e + 4 * h) % 8 = 4 * h := by omega
  have m1 : (8 * e + 4 * h + 1) % 8 = 4 * h + 1 := by omega
  have m2 : (8 * e + 4 * h + 2) % 8 = 4 * h + 2 := by omega
  have m3 : (8 * e + 4 * h + 3) % 8 = 4 * h + 3 := by omega
  rw [d0, d1, d2, d3, m0, m1, m2, m3]
  exact word32_of_bytes _ h hh

/-- The blocks `baseHasher` and `baseHasherSep` hash are the blocks of
`Hashers.rowBytes`: the hashers hash exactly the bytes of the row. -/
theorem bytesBlock_rowBytes (row : Array Goldilocks) :
    Blake3.bytesBlock (Hashers.rowBytes row) = Hashers.rowBlock row := by
  funext i
  have lo : ∀ m, LittleEndian.word32 (Hashers.rowBytes row) (64 * i + 4 * (2 * m)) =
      (Hashers.wordOrZero row (8 * i + m)).toUInt32 := by
    intro m
    rw [show 64 * i + 4 * (2 * m) = 8 * (8 * i + m) + 4 * 0 by omega,
      word32_rowBytes row _ 0 (by decide)]
    rfl
  have hi : ∀ m, LittleEndian.word32 (Hashers.rowBytes row) (64 * i + 4 * (2 * m + 1)) =
      (Hashers.wordOrZero row (8 * i + m) >>> 32).toUInt32 := by
    intro m
    rw [show 64 * i + 4 * (2 * m + 1) = 8 * (8 * i + m) + 4 * 1 by omega,
      word32_rowBytes row _ 1 (by decide)]
    rfl
  have l0 := lo 0; have l1 := lo 1; have l2 := lo 2; have l3 := lo 3
  have l4 := lo 4; have l5 := lo 5; have l6 := lo 6; have l7 := lo 7
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
  have h4 := hi 4; have h5 := hi 5; have h6 := hi 6; have h7 := hi 7
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at *
  simp only [Blake3.bytesBlock, Hashers.rowBlock, Hashers.wordsBlock, Nat.mul_zero, Nat.add_zero,
    Nat.reduceMul, l0, l1, l2, l3, l4, l5, l6, l7, h0, h1, h2, h3, h4, h5, h6, h7]

/-- A row of cubic-extension elements as the row of its base coordinates,
`c0`, `c1`, `c2` of each element in turn. -/
def flatten3 (row : Array GoldilocksExt3) : Array Goldilocks :=
  row.flatMap fun e => #[e.c0, e.c1, e.c2]

theorem flatten3_toList (row : Array GoldilocksExt3) :
    (flatten3 row).toList = row.toList.flatMap fun e => [e.c0, e.c1, e.c2] := by
  simp [flatten3, Array.toList_flatMap]

theorem flatten3_size (row : Array GoldilocksExt3) : (flatten3 row).size = 3 * row.size := by
  rw [← Array.length_toList, flatten3_toList, ← Array.length_toList]
  induction row.toList with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

theorem foldl_ext3PushBytes_toList (acc : ByteArray) (xs : List GoldilocksExt3) :
    (xs.foldl GoldilocksExt3.pushBytes acc).data.toList =
      acc.data.toList ++ (xs.flatMap fun e => [e.c0, e.c1, e.c2]).flatMap elemBytes := by
  induction xs generalizing acc with
  | nil => simp
  | cons e xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, GoldilocksExt3.pushBytes, pushBytes_toList,
      List.flatMap_append, List.append_assoc]
    simp

/-- The bytes of a row of cubic-extension elements are the bytes of the row of
its base coordinates. -/
theorem ext3RowBytes_eq_rowBytes_flatten3 (row : Array GoldilocksExt3) :
    Hashers.ext3RowBytes row = Hashers.rowBytes (flatten3 row) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [rowBytes_toList, flatten3_toList]
  simp only [Hashers.ext3RowBytes, ← Array.foldl_toList, foldl_ext3PushBytes_toList]
  rfl

theorem getD_flatMap_coords (xs : List GoldilocksExt3) (k : Nat) :
    (xs.flatMap fun e => [e.c0, e.c1, e.c2]).getD k Goldilocks.zero =
      (match k % 3 with
        | 0 => (xs.getD (k / 3) default).c0
        | 1 => (xs.getD (k / 3) default).c1
        | _ => (xs.getD (k / 3) default).c2) := by
  induction xs generalizing k with
  | nil =>
    simp only [List.flatMap_nil, List.getD_nil]
    split <;> rfl
  | cons a xs ih =>
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge k 3 with h | h
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      interval_cases k <;> rfl
    · rw [List.getD_append_right _ _ _ _ (by simpa using h), ih]
      have h1 : k / 3 = (k - 3) / 3 + 1 := by omega
      have h2 : k % 3 = (k - 3) % 3 := by omega
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
      rw [h1, h2, List.getD_cons_succ]

theorem ext3WordOrZero_eq (row : Array GoldilocksExt3) (k : Nat) :
    Hashers.ext3WordOrZero row k = Hashers.wordOrZero (flatten3 row) k := by
  rw [wordOrZero_eq, flatten3_toList, getD_flatMap_coords]
  unfold Hashers.ext3WordOrZero
  have hrow : row[k / 3]?.getD default = row.toList.getD (k / 3) default := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [hrow]
  obtain h | h | h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  all_goals simp only [h]

theorem ext3RowBlock_eq (row : Array GoldilocksExt3) :
    Hashers.ext3RowBlock row = Hashers.rowBlock (flatten3 row) := by
  funext i
  simp only [Hashers.ext3RowBlock, Hashers.rowBlock, ext3WordOrZero_eq]

/-- The blocks `ext3Hasher` and `ext3HasherSep` hash are the blocks of
`Hashers.ext3RowBytes`. -/
theorem bytesBlock_ext3RowBytes (row : Array GoldilocksExt3) :
    Blake3.bytesBlock (Hashers.ext3RowBytes row) = Hashers.ext3RowBlock row := by
  rw [ext3RowBytes_eq_rowBytes_flatten3, bytesBlock_rowBytes, ext3RowBlock_eq]

theorem rowBytes_size (row : Array Goldilocks) : (Hashers.rowBytes row).size = 8 * row.size := by
  rw [ByteArray.size, ← Array.length_toList, rowBytes_toList, ← Array.length_toList]
  induction row.toList with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, elemBytes_length, List.length_cons]
    omega

theorem ext3RowBytes_size (row : Array GoldilocksExt3) :
    (Hashers.ext3RowBytes row).size = 24 * row.size := by
  rw [ext3RowBytes_eq_rowBytes_flatten3, rowBytes_size, flatten3_size]
  omega

/-- Byte `t` of a 32-bit word, least significant first. -/
def byte32At (w : UInt32) (t : Nat) : UInt8 := (w >>> (8 * t).toUInt32).toUInt8

/-- The four bytes `LittleEndian.pushWord32` appends for a word. -/
def word32Bytes (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

theorem pushWord32_toList (bytes : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 bytes w).data.toList = bytes.data.toList ++ word32Bytes w := by
  simp [LittleEndian.pushWord32, word32Bytes, ByteArray.push, List.append_assoc]

theorem foldl_pushWord32_toList (acc : ByteArray) (ws : List UInt32) :
    (ws.foldl LittleEndian.pushWord32 acc).data.toList =
      acc.data.toList ++ ws.flatMap word32Bytes := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, pushWord32_toList, List.append_assoc]

/-- The eight words of a digest, first to last. -/
def digestWords (d : Digest) : List UInt32 := [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

theorem digest_toBytes_toList (d : Digest) :
    d.toBytes.data.toList = (digestWords d).flatMap word32Bytes := by
  unfold Digest.toBytes
  rw [foldl_pushWord32_toList]
  rfl

theorem getD_flatMap_word32Bytes (ws : List UInt32) (j : Nat) :
    (ws.flatMap word32Bytes).getD j 0 = byte32At (ws.getD (j / 4) 0) (j % 4) := by
  induction ws generalizing j with
  | nil =>
    simp only [List.flatMap_nil, List.getD_nil]
    simp [byte32At]
  | cons a ws ih =>
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge j 4 with h | h
    · rw [List.getD_append _ _ _ _ (by simpa [word32Bytes] using h)]
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp only [List.getD_cons_zero]
      interval_cases j <;> rfl
    · rw [List.getD_append_right _ _ _ _ (by simpa [word32Bytes] using h), ih]
      have h1 : j / 4 = (j - 4) / 4 + 1 := by omega
      have h2 : j % 4 = (j - 4) % 4 := by omega
      simp only [word32Bytes, List.length_cons, List.length_nil, Nat.reduceAdd]
      rw [h1, h2, List.getD_cons_succ]

private theorem testBit_byte32At (w : UInt32) (t i : Nat) (ht : t < 4) :
    (byte32At w t).toNat.testBit i = (decide (i < 8) && w.toNat.testBit (8 * t + i)) := by
  unfold byte32At
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have : (8 * t).toUInt32.toNat % 32 = 8 * t := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    omega
  rw [this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-- The four bytes of a 32-bit word, least significant first, read back as a
word. -/
theorem word32_of_bytes32 (w : UInt32) :
    (byte32At w 0).toUInt32 ||| ((byte32At w 1).toUInt32 <<< 8) |||
      ((byte32At w 2).toUInt32 <<< 16) ||| ((byte32At w 3).toUInt32 <<< 24) = w := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.testBit_or,
    Nat.shiftLeft_eq, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
    UInt32.reduceToNat, Nat.reduceMod,
    testBit_byte32At w 0 _ (by decide), testBit_byte32At w 1 _ (by decide),
    testBit_byte32At w 2 _ (by decide), testBit_byte32At w 3 _ (by decide)]
  have hw := w.toNat_lt
  rcases Nat.lt_or_ge i 8 with h0 | h0
  · simp [h0, show i < 32 by omega, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega,
      show ¬ 24 ≤ i by omega]
  rcases Nat.lt_or_ge i 16 with h1 | h1
  · simp [h0, show i < 32 by omega, show ¬ i < 8 by omega, show i - 8 < 8 by omega,
      show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, show 8 * 1 + (i - 8) = i by omega]
  rcases Nat.lt_or_ge i 24 with h2 | h2
  · simp [h0, h1, show i < 32 by omega, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show i - 16 < 8 by omega, show ¬ 24 ≤ i by omega, show 8 * 2 + (i - 16) = i by omega]
  rcases Nat.lt_or_ge i 32 with h3 | h3
  · simp [h0, h1, h2, h3, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show ¬ i - 16 < 8 by omega, show i - 24 < 8 by omega, show 8 * 3 + (i - 24) = i by omega]
  · have : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) h3))
    simp [show ¬ i < 32 by omega, show ¬ i < 8 by omega, this]

theorem word32_wordsBytes (ws : List UInt32) (k : Nat) :
    LittleEndian.word32 ⟨⟨ws.flatMap word32Bytes⟩⟩ (4 * k) = ws.getD k 0 := by
  unfold LittleEndian.word32
  simp only [byteOrZero_eq_getD, getD_flatMap_word32Bytes]
  have d0 : 4 * k / 4 = k := by omega
  have d1 : (4 * k + 1) / 4 = k := by omega
  have d2 : (4 * k + 2) / 4 = k := by omega
  have d3 : (4 * k + 3) / 4 = k := by omega
  have m0 : 4 * k % 4 = 0 := by omega
  have m1 : (4 * k + 1) % 4 = 1 := by omega
  have m2 : (4 * k + 2) % 4 = 2 := by omega
  have m3 : (4 * k + 3) % 4 = 3 := by omega
  rw [d0, d1, d2, d3, m0, m1, m2, m3]
  exact word32_of_bytes32 _

/-- The bytes of a pair of digests, left first. -/
def pairBytes (a b : Digest) : ByteArray := a.toBytes ++ b.toBytes

theorem pairBytes_eq (a b : Digest) :
    pairBytes a b = ⟨⟨(digestWords a ++ digestWords b).flatMap word32Bytes⟩⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [pairBytes, ByteArray.data_append, Array.toList_append, digest_toBytes_toList,
    List.flatMap_append]

theorem pairBytes_size (a b : Digest) : (pairBytes a b).size = 64 := by
  rw [pairBytes_eq]
  rfl

/-- The one block of the bytes of a pair of digests is the block `Blake3.pairBlock`. -/
theorem bytesBlock_pairBytes (a b : Digest) :
    Blake3.bytesBlock (pairBytes a b) 0 = Blake3.pairBlock a b := by
  rw [pairBytes_eq]
  simp only [Blake3.bytesBlock, Nat.mul_zero, Nat.zero_add]
  have w : ∀ k, LittleEndian.word32 ⟨⟨(digestWords a ++ digestWords b).flatMap word32Bytes⟩⟩
      (4 * k) = (digestWords a ++ digestWords b).getD k 0 := word32_wordsBytes _
  have w0 := w 0
  rw [Nat.mul_zero] at w0
  simp only [w, w0]
  rfl


/-- One keyed BLAKE3 evaluation: the digest of the payload bytes under the
chaining key and the domain flags of the input. -/
def keyedDigest (k : DomainSep.KeyedInput) : Digest :=
  Blake3.hashBlocksWith k.contextKey k.domainFlags k.payload.size (Blake3.bytesBlock k.payload)

theorem deriveKeyPair_eq (key a b : Digest) :
    Blake3.deriveKeyPair key a b =
      Blake3.hashBlocksWith key Blake3.flagDeriveKeyMaterial 64
        (Blake3.bytesBlock (pairBytes a b)) := by
  simp [Blake3.hashBlocksWith, Blake3.rootNodeWith, Blake3.finishNodeWith, Blake3.pushChunksWith,
    Blake3.chunkNodeWith, Blake3.chainBlocksWith, Blake3.Node.rootDigest, Blake3.deriveKeyPair,
    bytesBlock_pairBytes]
  congr 1

/-- The leaf hash of `baseHasherSep` is one keyed BLAKE3 evaluation on the
leaf input whose payload is `Hashers.rowBytes row`. -/
theorem baseHasherSep_hashRows (sep : DomainSep) (row : Array Goldilocks) :
    (baseHasherSep sep).hashRows row = keyedDigest (sep.leafInput (Hashers.rowBytes row)) := by
  simp only [baseHasherSep, keyedDigest, DomainSep.leafInput, Blake3.deriveKeyBlocks, rowBytes_size,
    bytesBlock_rowBytes]

/-- The leaf hash of `ext3HasherSep` is one keyed BLAKE3 evaluation on the
leaf input whose payload is `Hashers.ext3RowBytes row`. -/
theorem ext3HasherSep_hashRows (sep : DomainSep) (row : Array GoldilocksExt3) :
    (ext3HasherSep sep).hashRows row = keyedDigest (sep.leafInput (Hashers.ext3RowBytes row)) := by
  simp only [ext3HasherSep, keyedDigest, DomainSep.leafInput, Blake3.deriveKeyBlocks,
    ext3RowBytes_size, bytesBlock_ext3RowBytes]

/-- The compression of `baseHasherSep` is one keyed BLAKE3 evaluation on the
node input of the two digests. -/
theorem baseHasherSep_compress (sep : DomainSep) (a b : Digest) :
    (baseHasherSep sep).compress a b = keyedDigest (sep.nodeInput a b) := by
  simp only [baseHasherSep, keyedDigest, DomainSep.nodeInput]
  rw [deriveKeyPair_eq]
  show _ = Blake3.hashBlocksWith sep.compressKey Blake3.flagDeriveKeyMaterial (pairBytes a b).size
    (Blake3.bytesBlock (pairBytes a b))
  rw [pairBytes_size]

/-- The compression of `ext3HasherSep` is one keyed BLAKE3 evaluation on the
node input of the two digests. -/
theorem ext3HasherSep_compress (sep : DomainSep) (a b : Digest) :
    (ext3HasherSep sep).compress a b = keyedDigest (sep.nodeInput a b) :=
  baseHasherSep_compress sep a b

/-- The transcript hash of the domain-separated challenger is one keyed BLAKE3
evaluation on the transcript input. -/
theorem blake3Transcript_eq (sep : DomainSep) (input : ByteArray) :
    blake3Transcript sep input = (keyedDigest (sep.transcriptInput input)).toBytes := rfl

/-- A row of base elements and a row of cubic-extension elements whose base
coordinates are that row give the same leaf hash: the leaf encoding does not
record which of the two kinds of row was hashed. -/
theorem baseHasherSep_flatten3 (sep : DomainSep) (row : Array GoldilocksExt3) :
    (baseHasherSep sep).hashRows (flatten3 row) = (ext3HasherSep sep).hashRows row := by
  rw [baseHasherSep_hashRows, ext3HasherSep_hashRows, ext3RowBytes_eq_rowBytes_flatten3]

theorem bytes_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

/-- The eight bytes of a Goldilocks element determine it. -/
theorem pushBytes_injective (bytes : ByteArray) {a b : Goldilocks}
    (h : a.pushBytes bytes = b.pushBytes bytes) : a = b := by
  have hl := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [pushBytes_toList, List.append_cancel_left_eq] at hl
  have hr : Hashers.rowBytes #[a] = Hashers.rowBytes #[b] := by
    apply bytes_eq_of_toList
    simp only [rowBytes_toList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hl]
  have := DomainSep.rowBytes_injective hr
  simpa using this

/-- The leaf input of a row of base elements determines the row. -/
theorem leafInput_rowBytes_injective (sep : DomainSep) {r₁ r₂ : Array Goldilocks}
    (h : sep.leafInput (Hashers.rowBytes r₁) = sep.leafInput (Hashers.rowBytes r₂)) : r₁ = r₂ :=
  DomainSep.rowBytes_injective (congrArg DomainSep.KeyedInput.payload h)

/-- The leaf input of a row of cubic-extension elements determines the row. -/
theorem leafInput_ext3RowBytes_injective (sep : DomainSep) {r₁ r₂ : Array GoldilocksExt3}
    (h : sep.leafInput (Hashers.ext3RowBytes r₁) = sep.leafInput (Hashers.ext3RowBytes r₂)) :
    r₁ = r₂ :=
  DomainSep.ext3RowBytes_injective (congrArg DomainSep.KeyedInput.payload h)

/-- Without domain separation the bytes of a leaf and of an inner node can
coincide: eight zero elements and two zero digests are the same 64 bytes. The
plain hashers `baseHasher` and `Blake3.hashPair` both hash these bytes with
unkeyed BLAKE3. -/
theorem rowBytes_zero_eq_pairBytes :
    Hashers.rowBytes (Array.replicate 8 Goldilocks.zero) = pairBytes default default := by
  decide

/-! ## Transcript observations -/

/-- The bytes `ChallengerState.observe3` absorbs for one observation. -/
def obs3Bytes : Observation Goldilocks GoldilocksExt3 Digest → ByteArray
  | .base a => a.pushBytes ByteArray.empty
  | .ext e => e.pushBytes ByteArray.empty
  | .digest d => d.toBytes

/-- The number of bytes of an observation of each kind. -/
def obs3Width : Observation Goldilocks GoldilocksExt3 Digest → Nat
  | .base _ => 8
  | .ext _ => 24
  | .digest _ => 32

/-- The kind of an observation: base element, extension element or digest. -/
def obs3Kind : Observation Goldilocks GoldilocksExt3 Digest → Fin 3
  | .base _ => 0
  | .ext _ => 1
  | .digest _ => 2

theorem observe3_eq (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    s.observe3 o = s.observeBytes (obs3Bytes o) := by
  cases o <;> rfl

theorem ext3_pushBytes_eq (e : GoldilocksExt3) :
    e.pushBytes ByteArray.empty = Hashers.ext3RowBytes #[e] := by
  apply bytes_eq_of_toList
  rw [ext3RowBytes_eq_rowBytes_flatten3, rowBytes_toList, flatten3_toList]
  simp only [GoldilocksExt3.pushBytes, pushBytes_toList]
  simp

theorem digest_toBytes_size (d : Digest) : d.toBytes.size = 32 := by
  rw [ByteArray.size, ← Array.length_toList, digest_toBytes_toList]
  rfl

theorem obs3Bytes_size (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (obs3Bytes o).size = obs3Width o := by
  cases o with
  | base a =>
    show (a.pushBytes ByteArray.empty).size = 8
    rw [ByteArray.size, ← Array.length_toList, pushBytes_toList]
    rfl
  | ext e =>
    show (e.pushBytes ByteArray.empty).size = 24
    rw [ext3_pushBytes_eq, ext3RowBytes_size]
    rfl
  | digest d => exact digest_toBytes_size d

theorem obs3Width_eq_iff {o₁ o₂ : Observation Goldilocks GoldilocksExt3 Digest} :
    obs3Width o₁ = obs3Width o₂ ↔ obs3Kind o₁ = obs3Kind o₂ := by
  cases o₁ <;> cases o₂ <;> simp [obs3Width, obs3Kind]

/-- The bytes of one observation determine it, its kind included: the three
kinds have different widths. -/
theorem obs3Bytes_injective {o₁ o₂ : Observation Goldilocks GoldilocksExt3 Digest}
    (h : obs3Bytes o₁ = obs3Bytes o₂) : o₁ = o₂ := by
  have hw : obs3Width o₁ = obs3Width o₂ := by
    rw [← obs3Bytes_size, ← obs3Bytes_size, h]
  rcases o₁ with a₁ | e₁ | d₁ <;> rcases o₂ with a₂ | e₂ | d₂ <;> simp only [obs3Width] at hw <;>
    try omega
  · exact congrArg _ (pushBytes_injective _ h)
  · have h' : Hashers.ext3RowBytes #[e₁] = Hashers.ext3RowBytes #[e₂] := by
      simpa only [obs3Bytes, ext3_pushBytes_eq] using h
    have := DomainSep.ext3RowBytes_injective h'
    simp only [Array.singleton_inj] at this
    rw [this]
  · exact congrArg _ (DomainSep.digest_toBytes_injective h)

/-- The bytes absorbed for a list of observations: their encodings, one after
the other, with nothing in between. -/
def obs3ListBytes : List (Observation Goldilocks GoldilocksExt3 Digest) → ByteArray
  | [] => ByteArray.empty
  | o :: l => obs3Bytes o ++ obs3ListBytes l

theorem observeBytes_observeBytes (s : ChallengerState) (x y : ByteArray) :
    (s.observeBytes x).observeBytes y = s.observeBytes (x ++ y) := by
  simp [ChallengerState.observeBytes, ByteArray.append_assoc]

/-- Absorbing a nonempty list of observations absorbs `obs3ListBytes` of it. -/
theorem observeAll3_eq (hash : ByteArray → ByteArray) (s : ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (challenger3With hash).observeAll s (o :: l) = s.observeBytes (obs3ListBytes (o :: l)) := by
  induction l generalizing s o with
  | nil =>
    simp only [Challenger.observeAll, List.foldl_cons, List.foldl_nil, obs3ListBytes,
      ByteArray.append_empty]
    exact observe3_eq s o
  | cons o' l ih =>
    have := ih ((challenger3With hash).observe s o) o'
    simp only [Challenger.observeAll, List.foldl_cons] at this ⊢
    rw [this]
    show (s.observe3 o).observeBytes _ = _
    rw [observe3_eq, observeBytes_observeBytes]
    rfl

/-- Two lists of observations of the same kinds, in the same order, are
absorbed as the same bytes only if they are equal. -/
theorem obs3ListBytes_injective :
    ∀ {l₁ l₂ : List (Observation Goldilocks GoldilocksExt3 Digest)},
      l₁.map obs3Kind = l₂.map obs3Kind → obs3ListBytes l₁ = obs3ListBytes l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, hk, _ => by simp at hk
  | _ :: _, [], hk, _ => by simp at hk
  | o₁ :: l₁, o₂ :: l₂, hk, h => by
    simp only [List.map_cons, List.cons.injEq] at hk
    have hl := congrArg (fun x : ByteArray => x.data.toList) h
    simp only [obs3ListBytes, ByteArray.data_append, Array.toList_append] at hl
    have hlen : (obs3Bytes o₁).data.toList.length = (obs3Bytes o₂).data.toList.length := by
      have hw : ∀ o, (obs3Bytes o).data.toList.length = obs3Width o := fun o => by
        rw [Array.length_toList]; exact obs3Bytes_size o
      rw [hw, hw]
      exact obs3Width_eq_iff.mpr hk.1
    obtain ⟨h1, h2⟩ := List.append_inj hl hlen
    rw [obs3Bytes_injective (bytes_eq_of_toList h1),
      obs3ListBytes_injective hk.2 (bytes_eq_of_toList h2)]

/-- Without the kinds the absorbed bytes do not determine the observations: a
zero base element followed by a zero extension element is absorbed as the
same 32 bytes as the zero digest. -/
theorem obs3ListBytes_base_ext_eq_digest :
    obs3ListBytes [.base Goldilocks.zero, .ext GoldilocksExt3.zero] =
      obs3ListBytes [.digest default] := by
  decide

/-! ## The calls the domain-separated hashers and challenger make -/

/-- A call to keyed BLAKE3 made by the `v6` verifier: the hash of a leaf row,
the compression of two digests, or a hash of the transcript. A row of
cubic-extension elements is hashed as the leaf of its base coordinates
(`ext3HasherSep_hashRows_eq`). -/
inductive HashCall where
  /-- The hash of a leaf row of base elements. -/
  | leaf (row : Array Goldilocks)
  /-- The compression of two digests, left first. -/
  | node (left right : Digest)
  /-- A hash of the transcript input buffer. -/
  | transcript (input : ByteArray)

namespace HashCall

/-- The keyed input of a call. -/
def input (sep : DomainSep) : HashCall → DomainSep.KeyedInput
  | .leaf row => sep.leafInput (Hashers.rowBytes row)
  | .node left right => sep.nodeInput left right
  | .transcript bytes => sep.transcriptInput bytes

/-- Distinct calls have distinct keyed inputs: the encodings of rows, of pairs
of digests and of transcripts are injective, and the three kinds use three
distinct keys. So a byte-level oracle on keyed inputs answers distinct calls
independently. -/
theorem input_injective (sep : DomainSep) : Function.Injective (input sep) := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp only [input] at h
  · exact congrArg _ (leafInput_rowBytes_injective sep h)
  · exact absurd h (sep.leafInput_ne_nodeInput _ _ _)
  · exact absurd h (sep.leafInput_ne_transcriptInput _ _)
  · exact absurd h.symm (sep.leafInput_ne_nodeInput _ _ _)
  · obtain ⟨rfl, rfl⟩ := sep.nodeInput_injective h
    rfl
  · exact absurd h (sep.nodeInput_ne_transcriptInput _ _ _)
  · exact absurd h.symm (sep.leafInput_ne_transcriptInput _ _)
  · exact absurd h.symm (sep.nodeInput_ne_transcriptInput _ _ _)
  · exact congrArg _ (congrArg DomainSep.KeyedInput.payload h)

end HashCall

theorem baseHasherSep_hashRows_eq (sep : DomainSep) (row : Array Goldilocks) :
    (baseHasherSep sep).hashRows row = keyedDigest ((HashCall.leaf row).input sep) :=
  baseHasherSep_hashRows sep row

theorem ext3HasherSep_hashRows_eq (sep : DomainSep) (row : Array GoldilocksExt3) :
    (ext3HasherSep sep).hashRows row = keyedDigest ((HashCall.leaf (flatten3 row)).input sep) := by
  rw [ext3HasherSep_hashRows, ext3RowBytes_eq_rowBytes_flatten3]
  rfl

theorem hasherSep_compress_eq (sep : DomainSep) (a b : Digest) :
    (baseHasherSep sep).compress a b = keyedDigest ((HashCall.node a b).input sep) :=
  baseHasherSep_compress sep a b

theorem blake3Transcript_eq_call (sep : DomainSep) (input : ByteArray) :
    blake3Transcript sep input = (keyedDigest ((HashCall.transcript input).input sep)).toBytes :=
  rfl

end Cryptix.CertiFRI.P3.Encoding
