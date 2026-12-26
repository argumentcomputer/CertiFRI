import Cryptix.CertiBlake2b
import Cryptix.CertiBlake2b.Proofs
import Cryptix.CertiFRI.P3.Blake2b

/-!
# Exact Equivalence Bridge: `Cryptix.CertiBlake2b` ↔ `Cryptix.CertiFRI.P3.Blake2b`

100% Mathlib-free (`Init`/`Std`-only) unconditional equivalence between
`Cryptix.CertiBlake2b` (RFC 7693 `BLAKE2b-512` with `salt[0..16]` & `personal[0..16]`)
and `Cryptix.CertiFRI.P3.Blake2b` (the `CertiFRI` / `CertiWHIR` QROM/KAT implementation)
across EVERY type and operation:

* Canonical word-for-word bijections (`toP3Digest`/`ofP3Digest`, `toP3Block`/`ofP3Block`,
  `toP3State`/`ofP3State`) preserving `toBytes`, `ofBytes?`, and `toHex` identically.
* Exact equality across `byteOrZero`, `word64`, `pushWord64`, `pushWord32`, `iv`, `Block.zero`,
  `rotR64`, `mix`, `sigmaBlock`, `roundCol`, `roundDiag`, `round`, `roundsFrom`, `rounds12`,
  `initCompressState`, `finalizeCompress`, `compress`, `bytesBlock`, `pair64Block`,
  `initState` (when `salt = ByteArray.empty`), `addCounter`, `chainBlocks`, `hashBlocksFrom`,
  `hashWithInit`, `hashWithPersonal`, `hashKeyed`, `hash`, `hashPair64WithInit`, and
  `hashPair64WithPersonal` — for **ALL** inputs.
* Unconditional transfer of all `CertiFRI.P3.Blake2b` kernel-checked RFC 7693 KAT theorems
  (`kat_exact128`, `kat_multi129`, `kat_personal_abc`, `kat_hashPair64_exact128`) directly to
  `Cryptix.CertiBlake2b`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

set_option autoImplicit false

namespace Cryptix.CertiBlake2b.P3Bridge

open Cryptix.CertiBlake2b
private abbrev P3Digest64 := Cryptix.CertiFRI.P3.Digest64
private abbrev P3Block := Cryptix.CertiFRI.P3.Blake2b.Block
private abbrev P3State := Cryptix.CertiFRI.P3.Blake2b.State

/-! ## 1. Canonical Word-for-Word Conversions & Bijections -/

/-- Convert `Cryptix.CertiBlake2b.Digest64` to `Cryptix.CertiFRI.P3.Digest64`. -/
@[inline] def toP3Digest (d : Digest64) : P3Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Convert `Cryptix.CertiFRI.P3.Digest64` to `Cryptix.CertiBlake2b.Digest64`. -/
@[inline] def ofP3Digest (d : P3Digest64) : Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Convert `Cryptix.CertiBlake2b.Block` to `Cryptix.CertiFRI.P3.Blake2b.Block`. -/
@[inline] def toP3Block (b : Block) : P3Block :=
  ⟨b.m0, b.m1, b.m2, b.m3, b.m4, b.m5, b.m6, b.m7,
   b.m8, b.m9, b.m10, b.m11, b.m12, b.m13, b.m14, b.m15⟩

/-- Convert `Cryptix.CertiFRI.P3.Blake2b.Block` to `Cryptix.CertiBlake2b.Block`. -/
@[inline] def ofP3Block (b : P3Block) : Block :=
  ⟨b.m0, b.m1, b.m2, b.m3, b.m4, b.m5, b.m6, b.m7,
   b.m8, b.m9, b.m10, b.m11, b.m12, b.m13, b.m14, b.m15⟩

/-- Convert `Cryptix.CertiBlake2b.State` to `Cryptix.CertiFRI.P3.Blake2b.State`. -/
@[inline] def toP3State (s : State) : P3State :=
  ⟨s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15⟩

/-- Convert `Cryptix.CertiFRI.P3.Blake2b.State` to `Cryptix.CertiBlake2b.State`. -/
@[inline] def ofP3State (s : P3State) : State :=
  ⟨s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15⟩

@[simp] theorem ofP3Digest_toP3Digest (d : Digest64) : ofP3Digest (toP3Digest d) = d := by
  cases d; rfl

@[simp] theorem toP3Digest_ofP3Digest (d : P3Digest64) : toP3Digest (ofP3Digest d) = d := by
  cases d; rfl

theorem toP3Digest_injective {a b : Digest64} (h : toP3Digest a = toP3Digest b) : a = b := by
  have := congrArg ofP3Digest h
  simpa using this

theorem ofP3Digest_injective {a b : P3Digest64} (h : ofP3Digest a = ofP3Digest b) : a = b := by
  have := congrArg toP3Digest h
  simpa using this

@[simp] theorem ofP3Block_toP3Block (b : Block) : ofP3Block (toP3Block b) = b := by
  cases b; rfl

@[simp] theorem toP3Block_ofP3Block (b : P3Block) : toP3Block (ofP3Block b) = b := by
  cases b; rfl

@[simp] theorem ofP3State_toP3State (s : State) : ofP3State (toP3State s) = s := by
  cases s; rfl

@[simp] theorem toP3State_ofP3State (s : P3State) : toP3State (ofP3State s) = s := by
  cases s; rfl

/-! ## 2. Little-Endian Codec & Digest Serialization Equivalence -/

theorem byteOrZero_eq (bytes : ByteArray) (i : Nat) :
    Cryptix.CertiBlake2b.byteOrZero bytes i =
      Cryptix.CertiFRI.P3.LittleEndian.byteOrZero bytes i := rfl

theorem word64_eq (bytes : ByteArray) (i : Nat) :
    Cryptix.CertiBlake2b.word64 bytes i =
      Cryptix.CertiFRI.P3.LittleEndian.word64 bytes i := rfl

theorem pushWord64_eq (bytes : ByteArray) (w : UInt64) :
    Cryptix.CertiBlake2b.pushWord64 bytes w =
      Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bytes w := rfl

theorem pushWord32_eq (bytes : ByteArray) (w : UInt32) :
    Cryptix.CertiBlake2b.pushWord32 bytes w =
      Cryptix.CertiFRI.P3.LittleEndian.pushWord32 bytes w := rfl

theorem toBytes_toP3Digest (d : Digest64) :
    (toP3Digest d).toBytes = d.toBytes := rfl

theorem toBytes_ofP3Digest (d : P3Digest64) :
    (ofP3Digest d).toBytes = d.toBytes := rfl

theorem ofBytes?_toP3Digest (bytes : ByteArray) :
    (Digest64.ofBytes? bytes).map toP3Digest =
      Cryptix.CertiFRI.P3.Digest64.ofBytes? bytes := by
  unfold Digest64.ofBytes? Cryptix.CertiFRI.P3.Digest64.ofBytes?
  split <;> rfl

theorem toHex_toP3Digest (d : Digest64) :
    (toP3Digest d).toHex = d.toHex := rfl

/-! ## 3. Compression Core Equivalence -/

theorem iv_eq : toP3Digest Cryptix.CertiBlake2b.iv = Cryptix.CertiFRI.P3.Blake2b.iv := rfl

theorem blockZero_eq :
    toP3Block Cryptix.CertiBlake2b.Block.zero = Cryptix.CertiFRI.P3.Blake2b.Block.zero := rfl

theorem rotR64_eq (x n : UInt64) :
    Cryptix.CertiBlake2b.rotR64 x n = Cryptix.CertiFRI.P3.Blake2b.rotR64 x n := rfl

theorem mix_eq (a b c d x y : UInt64) :
    Cryptix.CertiBlake2b.mix a b c d x y = Cryptix.CertiFRI.P3.Blake2b.mix a b c d x y := rfl

theorem sigmaBlock_eq (r : Nat) (m : Block) :
    toP3Block (Cryptix.CertiBlake2b.sigmaBlock r m) =
      Cryptix.CertiFRI.P3.Blake2b.sigmaBlock r (toP3Block m) := by
  have hlt : r % 10 < 10 := Nat.mod_lt r (by decide)
  have hcases : r % 10 = 0 ∨ r % 10 = 1 ∨ r % 10 = 2 ∨ r % 10 = 3 ∨ r % 10 = 4 ∨
                r % 10 = 5 ∨ r % 10 = 6 ∨ r % 10 = 7 ∨ r % 10 = 8 ∨ r % 10 = 9 := by omega
  unfold Cryptix.CertiBlake2b.sigmaBlock Cryptix.CertiFRI.P3.Blake2b.sigmaBlock
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;> simp [h, toP3Block]

theorem roundCol_eq (s : State) (pm : Block) :
    toP3State (Cryptix.CertiBlake2b.roundCol s pm) =
      Cryptix.CertiFRI.P3.Blake2b.roundCol (toP3State s) (toP3Block pm) := rfl

theorem roundDiag_eq (s : State) (pm : Block) :
    toP3State (Cryptix.CertiBlake2b.roundDiag s pm) =
      Cryptix.CertiFRI.P3.Blake2b.roundDiag (toP3State s) (toP3Block pm) := rfl

theorem round_eq (r : Nat) (s : State) (m : Block) :
    toP3State (Cryptix.CertiBlake2b.round r s m) =
      Cryptix.CertiFRI.P3.Blake2b.round r (toP3State s) (toP3Block m) := by
  unfold Cryptix.CertiBlake2b.round Cryptix.CertiFRI.P3.Blake2b.round
  dsimp only
  rw [roundDiag_eq, roundCol_eq, sigmaBlock_eq]

theorem roundsFrom_eq (r k : Nat) (s : State) (m : Block) :
    toP3State (Cryptix.CertiBlake2b.roundsFrom r k s m) =
      Cryptix.CertiFRI.P3.Blake2b.roundsFrom r k (toP3State s) (toP3Block m) := by
  induction k generalizing r s with
  | zero => rfl
  | succ k ih =>
    simp only [Cryptix.CertiBlake2b.roundsFrom, Cryptix.CertiFRI.P3.Blake2b.roundsFrom]
    rw [ih, round_eq]

theorem rounds12_eq (s : State) (m : Block) :
    toP3State (Cryptix.CertiBlake2b.rounds12 s m) =
      Cryptix.CertiFRI.P3.Blake2b.rounds12 (toP3State s) (toP3Block m) :=
  roundsFrom_eq 0 12 s m

theorem initCompressState_eq (h : Digest64) (tLo tHi : UInt64) (isLast : Bool) :
    toP3State (Cryptix.CertiBlake2b.initCompressState h tLo tHi isLast) =
      Cryptix.CertiFRI.P3.Blake2b.initCompressState (toP3Digest h) tLo tHi isLast := rfl

theorem finalizeCompress_eq (h : Digest64) (v : State) :
    toP3Digest (Cryptix.CertiBlake2b.finalizeCompress h v) =
      Cryptix.CertiFRI.P3.Blake2b.finalizeCompress (toP3Digest h) (toP3State v) := rfl

theorem compress_eq (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool) :
    toP3Digest (Cryptix.CertiBlake2b.compress h m tLo tHi isLast) =
      Cryptix.CertiFRI.P3.Blake2b.compress (toP3Digest h) (toP3Block m) tLo tHi isLast := by
  unfold Cryptix.CertiBlake2b.compress Cryptix.CertiFRI.P3.Blake2b.compress
  rw [finalizeCompress_eq, rounds12_eq, initCompressState_eq]

theorem bytesBlock_eq (bytes : ByteArray) (offset : Nat) :
    toP3Block (Cryptix.CertiBlake2b.bytesBlock bytes offset) =
      Cryptix.CertiFRI.P3.Blake2b.bytesBlock bytes offset := rfl

theorem pair64Block_eq (left right : Digest64) :
    toP3Block (Cryptix.CertiBlake2b.pair64Block left right) =
      Cryptix.CertiFRI.P3.Blake2b.pair64Block (toP3Digest left) (toP3Digest right) := rfl

/-! ## 4. Parameter Block, Chaining & Full Hashing API Equivalence -/

theorem initState_eq (outLen keyLen : UInt8) (personal : ByteArray) :
    toP3Digest (Cryptix.CertiBlake2b.initState outLen keyLen ByteArray.empty personal) =
      Cryptix.CertiFRI.P3.Blake2b.initState outLen keyLen personal := by
  unfold Cryptix.CertiBlake2b.initState Cryptix.CertiFRI.P3.Blake2b.initState toP3Digest
  dsimp only
  have hz0 : word64 ByteArray.empty 0 = 0 := word64_empty 0
  have hz8 : word64 ByteArray.empty 8 = 0 := word64_empty 8
  have hxor4 : Cryptix.CertiBlake2b.iv.w4 ^^^ 0 = Cryptix.CertiBlake2b.iv.w4 := by decide
  have hxor5 : Cryptix.CertiBlake2b.iv.w5 ^^^ 0 = Cryptix.CertiBlake2b.iv.w5 := by decide
  rw [hz0, hz8, hxor4, hxor5]
  rfl

theorem initState512_eq (personal : ByteArray) :
    toP3Digest (Cryptix.CertiBlake2b.initState512 ByteArray.empty personal) =
      Cryptix.CertiFRI.P3.Blake2b.initState512 personal :=
  initState_eq 64 0 personal

theorem initState512Plain_eq :
    toP3Digest Cryptix.CertiBlake2b.initState512Plain =
      Cryptix.CertiFRI.P3.Blake2b.initState512Plain :=
  initState_eq 64 0 ByteArray.empty

theorem addCounter_eq (tLo tHi delta : UInt64) :
    Cryptix.CertiBlake2b.addCounter tLo tHi delta =
      Cryptix.CertiFRI.P3.Blake2b.addCounter tLo tHi delta := rfl

theorem chainBlocks_eq (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64)
    (startIdx n : Nat) :
    let (h', tLo', tHi') := Cryptix.CertiBlake2b.chainBlocks h blockAt tLo tHi startIdx n
    (toP3Digest h', tLo', tHi') =
      Cryptix.CertiFRI.P3.Blake2b.chainBlocks (toP3Digest h) (fun i => toP3Block (blockAt i))
        tLo tHi startIdx n := by
  induction n generalizing h tLo tHi startIdx with
  | zero => rfl
  | succ n ih =>
    simp only [Cryptix.CertiBlake2b.chainBlocks, Cryptix.CertiFRI.P3.Blake2b.chainBlocks]
    rw [addCounter_eq]
    have hih := ih
      (Cryptix.CertiBlake2b.compress h (blockAt startIdx)
        (Cryptix.CertiFRI.P3.Blake2b.addCounter tLo tHi 128).1
        (Cryptix.CertiFRI.P3.Blake2b.addCounter tLo tHi 128).2 false)
      (Cryptix.CertiFRI.P3.Blake2b.addCounter tLo tHi 128).1
      (Cryptix.CertiFRI.P3.Blake2b.addCounter tLo tHi 128).2
      (startIdx + 1)
    rw [compress_eq] at hih
    exact hih

theorem hashBlocksFrom_eq (h : Digest64) (tLo tHi : UInt64) (totalLen : Nat)
    (blockAt : Nat → Block) :
    toP3Digest (Cryptix.CertiBlake2b.hashBlocksFrom h tLo tHi totalLen blockAt) =
      Cryptix.CertiFRI.P3.Blake2b.hashBlocksFrom (toP3Digest h) tLo tHi totalLen
        (fun i => toP3Block (blockAt i)) := by
  unfold Cryptix.CertiBlake2b.hashBlocksFrom Cryptix.CertiFRI.P3.Blake2b.hashBlocksFrom
  split
  · rw [compress_eq, blockZero_eq]
  · dsimp only
    have hch := chainBlocks_eq h blockAt tLo tHi 0 ((totalLen - 1) / 128)
    dsimp only at hch
    rw [compress_eq, addCounter_eq]
    cases h1 : Cryptix.CertiBlake2b.chainBlocks h blockAt tLo tHi 0 ((totalLen - 1) / 128) with
    | mk hPre rest =>
      cases rest with
      | mk tLoPre tHiPre =>
        rw [h1] at hch
        rw [← hch]

theorem hashWithInit_eq (h : Digest64) (bytes : ByteArray) :
    toP3Digest (Cryptix.CertiBlake2b.hashWithInit h bytes) =
      Cryptix.CertiFRI.P3.Blake2b.hashWithInit (toP3Digest h) bytes := by
  unfold Cryptix.CertiBlake2b.hashWithInit Cryptix.CertiFRI.P3.Blake2b.hashWithInit
  rw [hashBlocksFrom_eq]
  rfl

theorem hashWithPersonal_eq (personal bytes : ByteArray) :
    toP3Digest (Cryptix.CertiBlake2b.hashWithPersonal personal bytes) =
      Cryptix.CertiFRI.P3.Blake2b.hashWithPersonal personal bytes := by
  unfold Cryptix.CertiBlake2b.hashWithPersonal Cryptix.CertiFRI.P3.Blake2b.hashWithPersonal
  rw [hashWithInit_eq, initState512_eq]

theorem hashKeyed_eq (key personal bytes : ByteArray) :
    toP3Digest (Cryptix.CertiBlake2b.hashKeyed key personal bytes) =
      Cryptix.CertiFRI.P3.Blake2b.hashKeyed key personal bytes := by
  unfold Cryptix.CertiBlake2b.hashKeyed Cryptix.CertiBlake2b.hashKeyedWithSaltPersonal
    Cryptix.CertiBlake2b.hashWithSaltPersonal Cryptix.CertiFRI.P3.Blake2b.hashKeyed
    Cryptix.CertiFRI.P3.Blake2b.hashWithPersonal
  by_cases hk : key.size = 0
  · simp only [hk, ↓reduceIte]
    rw [hashWithInit_eq, initState512_eq]
  · simp only [hk, ↓reduceIte]
    by_cases hb : bytes.size = 0
    · simp only [hb, ↓reduceIte]
      rw [compress_eq, initState_eq, bytesBlock_eq]
    · simp only [hb, ↓reduceIte]
      rw [hashBlocksFrom_eq, compress_eq, initState_eq, bytesBlock_eq]
      rfl

theorem hash_eq (bytes : ByteArray) :
    toP3Digest (Cryptix.CertiBlake2b.hash bytes) =
      Cryptix.CertiFRI.P3.Blake2b.hash bytes := by
  unfold Cryptix.CertiBlake2b.hash Cryptix.CertiFRI.P3.Blake2b.hash
  rw [hashWithInit_eq, initState512Plain_eq]

theorem hashPair64WithInit_eq (h left right : Digest64) :
    toP3Digest (Cryptix.CertiBlake2b.hashPair64WithInit h left right) =
      Cryptix.CertiFRI.P3.Blake2b.hashPair64WithInit (toP3Digest h)
        (toP3Digest left) (toP3Digest right) := by
  unfold Cryptix.CertiBlake2b.hashPair64WithInit Cryptix.CertiFRI.P3.Blake2b.hashPair64WithInit
  rw [compress_eq, pair64Block_eq]

theorem hashPair64WithPersonal_eq (personal : ByteArray) (left right : Digest64) :
    toP3Digest (Cryptix.CertiBlake2b.hashPair64WithSaltPersonal ByteArray.empty personal left right) =
      Cryptix.CertiFRI.P3.Blake2b.hashPair64WithPersonal personal
        (toP3Digest left) (toP3Digest right) := by
  unfold Cryptix.CertiBlake2b.hashPair64WithSaltPersonal
    Cryptix.CertiFRI.P3.Blake2b.hashPair64WithPersonal
  rw [hashPair64WithInit_eq, initState512_eq]

/-! ## 5. Unconditional Transfer of RFC 7693 Multi-Block & Personalized KATs -/

/-- Transferred 128-byte single-block RFC 7693 KAT (`0..127`) for `Cryptix.CertiBlake2b.hash`. -/
theorem kat_exact128_transferred :
    Cryptix.CertiBlake2b.hash Cryptix.CertiFRI.P3.Blake2b.kat128Input =
      ofP3Digest Cryptix.CertiFRI.P3.Blake2b.katDigestExact128 := by
  apply toP3Digest_injective
  rw [hash_eq, toP3Digest_ofP3Digest]
  exact Cryptix.CertiFRI.P3.Blake2b.kat_exact128

/-- Transferred 129-byte two-block RFC 7693 KAT (`0..128`) for `Cryptix.CertiBlake2b.hash`. -/
theorem kat_multi129_transferred :
    Cryptix.CertiBlake2b.hash Cryptix.CertiFRI.P3.Blake2b.kat129Input =
      ofP3Digest Cryptix.CertiFRI.P3.Blake2b.katDigestMulti129 := by
  apply toP3Digest_injective
  rw [hash_eq, toP3Digest_ofP3Digest]
  exact Cryptix.CertiFRI.P3.Blake2b.kat_multi129

/-- Transferred 16-byte personalized RFC 7693 KAT (`"ix/v6/b2b/leaf"` on `"abc"`). -/
theorem kat_personal_abc_transferred :
    Cryptix.CertiBlake2b.hashWithPersonal "ix/v6/b2b/leaf".toUTF8 "abc".toUTF8 =
      ofP3Digest Cryptix.CertiFRI.P3.Blake2b.katDigestPersonalAbc := by
  apply toP3Digest_injective
  rw [hashWithPersonal_eq, toP3Digest_ofP3Digest]
  exact Cryptix.CertiFRI.P3.Blake2b.kat_personal_abc

/-- Transferred 1-block 2-to-1 compression KAT (`hashPair64` vs `hash` on `0..127`). -/
theorem kat_hashPair64_exact128_transferred :
    Cryptix.CertiBlake2b.hashPair64WithInit Cryptix.CertiBlake2b.initState512Plain
      (ofP3Digest Cryptix.CertiFRI.P3.Blake2b.katPairLeft)
      (ofP3Digest Cryptix.CertiFRI.P3.Blake2b.katPairRight) =
      Cryptix.CertiBlake2b.hash Cryptix.CertiFRI.P3.Blake2b.kat128Input := by
  apply toP3Digest_injective
  rw [hashPair64WithInit_eq, initState512Plain_eq, toP3Digest_ofP3Digest,
      toP3Digest_ofP3Digest, hash_eq]
  exact Cryptix.CertiFRI.P3.Blake2b.kat_hashPair64_exact128

end Cryptix.CertiBlake2b.P3Bridge
