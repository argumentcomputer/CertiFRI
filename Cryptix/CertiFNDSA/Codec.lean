/-
  NIST FIPS 206 (FN-DSA / Falcon) cryptographic codecs & XOF hashing:
  - `hashToPoint`: exact Falcon `SHAKE256(nonce || msg)` rejection sampling
    (`< 5*q = 61445`, modulo `q = 12289`), with proved `hashToPoint_canon`.
  - `pkEncode` / `pkDecode`: canonical 14-bit big-endian public-key encoding
    with header byte `0x00 + logn` and strict `< 12289` validation, with proved
    `pkEncode_size` and `pkDecode_pkEncode`.
  - `compEncode` / `compDecode`: exact Falcon Golomb-Rice compressed signature
    encoding (1 sign bit + 7 low bits + unary high quotient, MSB-first) with
    strict `|x| ≤ 2047`, strict `-0` rejection, and canonical zero-padding check,
    with proved `compEncode_size` and `compDecode_compEncode`.
  - `sigEncode` / `sigDecode`: full FIPS 206 padded signature envelope
    (`[0x30 + logn] || nonce(40 B) || comp(s2)`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.Sha3
public import Cryptix.CertiFNDSA.Params
public import Cryptix.CertiFNDSA.Ntt

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiFNDSA.Codec

open Cryptix.Sha3
open Cryptix.CertiFNDSA
open Cryptix.CertiFNDSA.Ntt

/-! ## 1. `hashToPoint` (`SHAKE256` Rejection Sampling `< 5*q` mod `q`) -/

def hashToPointLoop (n : Nat) (xof : XofState) (buf : ByteArray) (pos : Nat)
    (acc : Array UInt32) : Nat → Array UInt32
  | 0 =>
    if acc.size ≥ n then acc.extract 0 n
    else acc ++ Array.replicate (n - acc.size) 0
  | fuel + 1 =>
    if acc.size ≥ n then acc.extract 0 n
    else if pos + 1 < buf.size then
      let b0 := (buf[pos]!).toNat
      let b1 := (buf[pos + 1]!).toNat
      let t := b0 * 256 + b1
      if t < hashRejBound then
        hashToPointLoop n xof buf (pos + 2) (acc.push (t % q).toUInt32) fuel
      else
        hashToPointLoop n xof buf (pos + 2) acc fuel
    else
      let (blk, xof') := xof.squeezeBlock
      hashToPointLoop n xof' blk 0 acc fuel

/-- Exact Falcon `HashToPoint`: absorbs `nonce || msg` into `SHAKE256` and
    performs rejection sampling on big-endian 16-bit integers `< 5*q = 61445`
    reduced modulo `q = 12289` until `n` canonical coefficients are collected. -/
def hashToPoint (n : Nat) (nonce msg : ByteArray) : Poly :=
  let xof := XofState.init256 (nonce ++ msg)
  hashToPointLoop n xof ByteArray.empty 0 (Array.emptyWithCapacity n) (16 * n + 64)

private theorem hashToPointLoop_canon (n : Nat) (xof : XofState) (buf : ByteArray)
    (pos : Nat) (acc : Array UInt32) (fuel : Nat)
    (hacc : ∀ i, (hi : i < acc.size) → (acc[i]'hi).toNat < q) :
    Poly.IsCanonical n (hashToPointLoop n xof buf pos acc fuel) := by
  induction fuel generalizing xof buf pos acc with
  | zero =>
    unfold hashToPointLoop
    by_cases hge : acc.size ≥ n
    · rw [ite_eq_left hge]
      refine ⟨by simp [Array.size_extract]; omega, fun i hi => ?_⟩
      have hsz : i < (acc.extract 0 n).size := by simp [Array.size_extract]; omega
      simp only [Poly.coeff, dite_eq_left hsz, Array.getElem_extract, Nat.zero_add]
      exact hacc i (by omega)
    · rw [ite_eq_right hge]
      refine ⟨by simp; omega, fun i hi => ?_⟩
      have hsz : i < (acc ++ Array.replicate (n - acc.size) 0).size := by simp; omega
      simp only [Poly.coeff, dite_eq_left hsz, Array.getElem_append]
      split
      · rename_i hlt; exact hacc i hlt
      · simp; decide
  | succ f ih =>
    unfold hashToPointLoop
    by_cases hge : acc.size ≥ n
    · rw [ite_eq_left hge]
      refine ⟨by simp [Array.size_extract]; omega, fun i hi => ?_⟩
      have hsz : i < (acc.extract 0 n).size := by simp [Array.size_extract]; omega
      simp only [Poly.coeff, dite_eq_left hsz, Array.getElem_extract, Nat.zero_add]
      exact hacc i (by omega)
    · rw [ite_eq_right hge]
      by_cases hpos : pos + 1 < buf.size
      · rw [ite_eq_left hpos]
        dsimp only
        by_cases hrej : (buf[pos]!).toNat * 256 + (buf[pos + 1]!).toNat < hashRejBound
        · rw [ite_eq_left hrej]
          apply ih
          intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i < acc.size
          · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
          · have heq : i = acc.size := by omega
            subst heq
            rw [Array.getElem_push_eq]
            have hmod : (((buf[pos]!).toNat * 256 + (buf[pos + 1]!).toNat) % q) < q :=
              Nat.mod_lt _ (by decide)
            simp only [Nat.toUInt32, UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (Nat.lt_trans hmod (by decide))]
            exact hmod
        · rw [ite_eq_right hrej]
          exact ih xof buf (pos + 2) acc hacc
      · rw [ite_eq_right hpos]
        exact ih (xof.squeezeBlock).2 (xof.squeezeBlock).1 0 acc hacc

theorem hashToPoint_canon (n : Nat) (nonce msg : ByteArray) :
    Poly.IsCanonical n (hashToPoint n nonce msg) := by
  unfold hashToPoint
  apply hashToPointLoop_canon
  intro i hi
  simp at hi

/-! ## 2. Canonical 14-Bit Public-Key Encoding (`pkEncode` / `pkDecode`) -/

/-- Pack 4 canonical 14-bit coefficients `(c0, c1, c2, c3)` MSB-first into 7 bytes. -/
@[inline] def pack4x14 (c0 c1 c2 c3 : UInt32) :
    UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
  let b0 := ((c0 >>> 6) &&& 0xFF).toUInt8
  let b1 := (((c0 &&& 0x3F) <<< 2) ||| ((c1 >>> 12) &&& 0x03)).toUInt8
  let b2 := ((c1 >>> 4) &&& 0xFF).toUInt8
  let b3 := (((c1 &&& 0x0F) <<< 4) ||| ((c2 >>> 10) &&& 0x0F)).toUInt8
  let b4 := ((c2 >>> 2) &&& 0xFF).toUInt8
  let b5 := (((c2 &&& 0x03) <<< 6) ||| ((c3 >>> 8) &&& 0x3F)).toUInt8
  let b6 := (c3 &&& 0xFF).toUInt8
  (b0, b1, b2, b3, b4, b5, b6)

/-- Unpack 7 bytes MSB-first into 4 14-bit coefficients `(c0, c1, c2, c3)`. -/
@[inline] def unpack4x14 (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    UInt32 × UInt32 × UInt32 × UInt32 :=
  let u0 := b0.toUInt32
  let u1 := b1.toUInt32
  let u2 := b2.toUInt32
  let u3 := b3.toUInt32
  let u4 := b4.toUInt32
  let u5 := b5.toUInt32
  let u6 := b6.toUInt32
  let c0 := (u0 <<< 6) ||| (u1 >>> 2)
  let c1 := ((u1 &&& 0x03) <<< 12) ||| (u2 <<< 4) ||| (u3 >>> 4)
  let c2 := ((u3 &&& 0x0F) <<< 10) ||| (u4 <<< 2) ||| (u5 >>> 6)
  let c3 := ((u5 &&& 0x3F) <<< 8) ||| u6
  (c0, c1, c2, c3)

private theorem bv32_bit_false_of_lt (x : UInt32) (k : Nat) (hx : x.toNat < 2 ^ k)
    (i : Nat) (hi32 : i < 32) (hi : k ≤ i) :
    x.toBitVec.getLsbD i = false := by
  rw [BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hlt : x.toBitVec.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx hpow
  rw [Nat.div_eq_of_lt hlt]; decide

private theorem bv32_mask_bit (m i : Nat) (hi : i < 32) :
    (UInt32.ofNat (2 ^ m - 1)).toBitVec.getLsbD i = decide (i < m) := by
  rw [show (UInt32.ofNat (2 ^ m - 1)).toBitVec = BitVec.ofNat 32 (2 ^ m - 1) from rfl,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem unpack4x14_pack4x14 (c0 c1 c2 c3 : UInt32)
    (h0 : c0.toNat < 16384) (h1 : c1.toNat < 16384)
    (h2 : c2.toNat < 16384) (h3 : c3.toNat < 16384) :
    let (b0, b1, b2, b3, b4, b5, b6) := pack4x14 c0 c1 c2 c3
    unpack4x14 b0 b1 b2 b3 b4 b5 b6 = (c0, c1, c2, c3) := by
  unfold pack4x14 unpack4x14
  dsimp only
  have hc0 : ∀ i, i < 32 → 14 ≤ i → c0.toBitVec.getLsbD i = false := bv32_bit_false_of_lt c0 14 h0
  have hc1 : ∀ i, i < 32 → 14 ≤ i → c1.toBitVec.getLsbD i = false := bv32_bit_false_of_lt c1 14 h1
  have hc2 : ∀ i, i < 32 → 14 ≤ i → c2.toBitVec.getLsbD i = false := bv32_bit_false_of_lt c2 14 h2
  have hc3 : ∀ i, i < 32 → 14 ≤ i → c3.toBitVec.getLsbD i = false := bv32_bit_false_of_lt c3 14 h3
  have hm8 : ∀ i, i < 32 → (0xFF : UInt32).toBitVec.getLsbD i = decide (i < 8) := fun i hi =>
    bv32_mask_bit 8 i hi
  have hm6 : ∀ i, i < 32 → (0x3F : UInt32).toBitVec.getLsbD i = decide (i < 6) := fun i hi =>
    bv32_mask_bit 6 i hi
  have hm4 : ∀ i, i < 32 → (0x0F : UInt32).toBitVec.getLsbD i = decide (i < 4) := fun i hi =>
    bv32_mask_bit 4 i hi
  have hm2 : ∀ i, i < 32 → (0x03 : UInt32).toBitVec.getLsbD i = decide (i < 2) := fun i hi =>
    bv32_mask_bit 2 i hi
  have hcast : ∀ (x : UInt32) (i : Nat),
      (x.toUInt8.toUInt32).toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
    intro x i
    simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · simp [h8, show i < 32 by omega]
    · simp [h8]
  have hshl : ∀ (x k : UInt32) (hk : k.toNat < 32) (i : Nat) (hi : i < 32),
      (x <<< k).toBitVec.getLsbD i = (decide (k.toNat ≤ i) && x.toBitVec.getLsbD (i - k.toNat)) := by
    intro x k hk i hi
    have hbv : (x <<< k).toBitVec = x.toBitVec <<< k.toNat := by
      apply BitVec.eq_of_toNat_eq
      change (x <<< k).toNat = (x.toBitVec <<< k.toNat).toNat
      rw [UInt32.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hk]
      rfl
    rw [hbv, BitVec.getLsbD_shiftLeft]
    by_cases hle : k.toNat ≤ i
    · simp [hi, hle, Nat.not_lt_of_ge hle]
    · simp [hi, hle, Nat.lt_of_not_ge hle]
  have hshr : ∀ (x k : UInt32) (hk : k.toNat < 32) (i : Nat) (hi : i < 32),
      (x >>> k).toBitVec.getLsbD i = x.toBitVec.getLsbD (k.toNat + i) := by
    intro x k hk i hi
    have hbv : (x >>> k).toBitVec = x.toBitVec >>> k.toNat := by
      apply BitVec.eq_of_toNat_eq
      change (x >>> k).toNat = (x.toBitVec >>> k.toNat).toNat
      rw [UInt32.toNat_shiftRight, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hk]
      rfl
    rw [hbv, BitVec.getLsbD_ushiftRight]
  have e0 : (((((c0 >>> 6) &&& 0xFF).toUInt8).toUInt32 <<< 6) |||
      (((((c0 &&& 0x3F) <<< 2) ||| ((c1 >>> 12) &&& 0x03)).toUInt8).toUInt32 >>> 2)) = c0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or,
        hshl _ 6 (by decide) i hi, hshr _ 2 (by decide) i hi]
    have h6 : (6 : UInt32).toNat = 6 := rfl
    have h2 : (2 : UInt32).toNat = 2 := rfl
    rw [h6, h2]
    by_cases hlt6 : i < 6
    · have h2i : 2 + i < 32 := by omega
      simp only [show ¬ (6 ≤ i) by omega, decide_false, Bool.false_and, Bool.false_or,
                 hcast _ (2 + i), show 2 + i < 8 by omega, decide_true, Bool.true_and,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 hshl _ 2 (by decide) (2 + i) h2i, h2, show 2 ≤ 2 + i by omega,
                 show 2 + i - 2 = i by omega, UInt32.toBitVec_and, BitVec.getLsbD_and,
                 hm6 i hi, hlt6, Bool.and_true,
                 hm2 (2 + i) h2i, show ¬ (2 + i < 2) by omega, Bool.and_false, Bool.or_false]
    · by_cases hlt14 : i < 14
      · have hi6 : i - 6 < 32 := by omega
        simp only [show 6 ≤ i by omega, decide_true, Bool.true_and,
                   hcast _ (i - 6), show i - 6 < 8 by omega,
                   UInt32.toBitVec_and, BitVec.getLsbD_and, hm8 (i - 6) hi6,
                   Bool.and_true,
                   hshr c0 6 (by decide) (i - 6) hi6, h6, show 6 + (i - 6) = i by omega,
                   hcast _ (2 + i), show ¬ (2 + i < 8) by omega, decide_false, Bool.false_and, Bool.or_false]
      · rw [hc0 i hi (by omega)]
        simp only [show 6 ≤ i by omega, decide_true, Bool.true_and,
                   hcast _ (i - 6), show ¬ (i - 6 < 8) by omega, decide_false, Bool.false_and,
                   hcast _ (2 + i), show ¬ (2 + i < 8) by omega, Bool.or_false]
  have e1 : (((((((c0 &&& 0x3F) <<< 2) ||| ((c1 >>> 12) &&& 0x03)).toUInt8).toUInt32 &&& 0x03) <<< 12) |||
      ((((c1 >>> 4) &&& 0xFF).toUInt8).toUInt32 <<< 4) |||
      (((((c1 &&& 0x0F) <<< 4) ||| ((c2 >>> 10) &&& 0x0F)).toUInt8).toUInt32 >>> 4)) = c1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
        hshl _ 12 (by decide) i hi, hshl _ 4 (by decide) i hi, hshr _ 4 (by decide) i hi]
    have h12 : (12 : UInt32).toNat = 12 := rfl
    have h4 : (4 : UInt32).toNat = 4 := rfl
    have h2 : (2 : UInt32).toNat = 2 := rfl
    rw [h12, h4]
    by_cases hlt4 : i < 4
    · have h4i : 4 + i < 32 := by omega
      simp only [show ¬ (12 ≤ i) by omega, show ¬ (4 ≤ i) by omega, decide_false, Bool.false_and, Bool.false_or,
                 hcast _ (4 + i), show 4 + i < 8 by omega, decide_true, Bool.true_and,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 hshl _ 4 (by decide) (4 + i) h4i, h4, show 4 ≤ 4 + i by omega,
                 show 4 + i - 4 = i by omega, UInt32.toBitVec_and, BitVec.getLsbD_and,
                 hm4 i hi, hlt4, Bool.and_true,
                 hm4 (4 + i) h4i, show ¬ (4 + i < 4) by omega, Bool.and_false, Bool.or_false]
    · by_cases hlt12 : i < 12
      · have hi4 : i - 4 < 32 := by omega
        simp only [show ¬ (12 ≤ i) by omega, show 4 ≤ i by omega, decide_false, decide_true,
                   Bool.false_and, Bool.false_or, Bool.true_and,
                   hcast _ (i - 4), show i - 4 < 8 by omega,
                   UInt32.toBitVec_and, BitVec.getLsbD_and, hm8 (i - 4) hi4,
                   Bool.and_true,
                   hshr c1 4 (by decide) (i - 4) hi4, h4, show 4 + (i - 4) = i by omega,
                   hcast _ (4 + i), show ¬ (4 + i < 8) by omega, Bool.or_false]
      · by_cases hlt14 : i < 14
        · have hi12 : i - 12 < 32 := by omega
          simp only [show 12 ≤ i by omega, show 4 ≤ i by omega, decide_true, Bool.true_and,
                     UInt32.toBitVec_and, BitVec.getLsbD_and, hm2 (i - 12) hi12,
                     show i - 12 < 2 by omega, Bool.and_true,
                     hcast _ (i - 12), show i - 12 < 8 by omega,
                     UInt32.toBitVec_or, BitVec.getLsbD_or,
                     hshl _ 2 (by decide) (i - 12) hi12, h2, show ¬ (2 ≤ i - 12) by omega, decide_false, Bool.false_and, Bool.false_or,
                     hshr c1 12 (by decide) (i - 12) hi12, h12, show 12 + (i - 12) = i by omega,
                     hcast _ (i - 4), show ¬ (i - 4 < 8) by omega, Bool.or_false,
                     hcast _ (4 + i), show ¬ (4 + i < 8) by omega]
        · have hi12 : i - 12 < 32 := by omega
          rw [hc1 i hi (by omega)]
          simp only [show 12 ≤ i by omega, show 4 ≤ i by omega, decide_true,
                     UInt32.toBitVec_and, BitVec.getLsbD_and, hm2 (i - 12) hi12,
                     show ¬ (i - 12 < 2) by omega, decide_false, Bool.and_false,
                     hcast _ (i - 4), show ¬ (i - 4 < 8) by omega, Bool.false_and,
                     hcast _ (4 + i), show ¬ (4 + i < 8) by omega, Bool.or_false]
  have e2 : (((((((c1 &&& 0x0F) <<< 4) ||| ((c2 >>> 10) &&& 0x0F)).toUInt8).toUInt32 &&& 0x0F) <<< 10) |||
      ((((c2 >>> 2) &&& 0xFF).toUInt8).toUInt32 <<< 2) |||
      (((((c2 &&& 0x03) <<< 6) ||| ((c3 >>> 8) &&& 0x3F)).toUInt8).toUInt32 >>> 6)) = c2 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
        hshl _ 10 (by decide) i hi, hshl _ 2 (by decide) i hi, hshr _ 6 (by decide) i hi]
    have h10 : (10 : UInt32).toNat = 10 := rfl
    have h6 : (6 : UInt32).toNat = 6 := rfl
    have h4 : (4 : UInt32).toNat = 4 := rfl
    have h2 : (2 : UInt32).toNat = 2 := rfl
    rw [h10, h2, h6]
    by_cases hlt2 : i < 2
    · have h6i : 6 + i < 32 := by omega
      simp only [show ¬ (10 ≤ i) by omega, show ¬ (2 ≤ i) by omega, decide_false, Bool.false_and, Bool.false_or,
                 hcast _ (6 + i), show 6 + i < 8 by omega, decide_true, Bool.true_and,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 hshl _ 6 (by decide) (6 + i) h6i, h6, show 6 ≤ 6 + i by omega,
                 show 6 + i - 6 = i by omega, UInt32.toBitVec_and, BitVec.getLsbD_and,
                 hm2 i hi, hlt2, Bool.and_true,
                 hm6 (6 + i) h6i, show ¬ (6 + i < 6) by omega, Bool.and_false, Bool.or_false]
    · by_cases hlt10 : i < 10
      · have hi2 : i - 2 < 32 := by omega
        simp only [show ¬ (10 ≤ i) by omega, show 2 ≤ i by omega, decide_false, decide_true,
                   Bool.false_and, Bool.false_or, Bool.true_and,
                   hcast _ (i - 2), show i - 2 < 8 by omega,
                   UInt32.toBitVec_and, BitVec.getLsbD_and, hm8 (i - 2) hi2,
                   Bool.and_true,
                   hshr c2 2 (by decide) (i - 2) hi2, h2, show 2 + (i - 2) = i by omega,
                   hcast _ (6 + i), show ¬ (6 + i < 8) by omega, Bool.or_false]
      · by_cases hlt14 : i < 14
        · have hi10 : i - 10 < 32 := by omega
          simp only [show 10 ≤ i by omega, show 2 ≤ i by omega, decide_true, Bool.true_and,
                     UInt32.toBitVec_and, BitVec.getLsbD_and, hm4 (i - 10) hi10,
                     show i - 10 < 4 by omega, Bool.and_true,
                     hcast _ (i - 10), show i - 10 < 8 by omega,
                     UInt32.toBitVec_or, BitVec.getLsbD_or,
                     hshl _ 4 (by decide) (i - 10) hi10, h4, show ¬ (4 ≤ i - 10) by omega, decide_false, Bool.false_and, Bool.false_or,
                     hshr c2 10 (by decide) (i - 10) hi10, h10, show 10 + (i - 10) = i by omega,
                     hcast _ (i - 2), show ¬ (i - 2 < 8) by omega, Bool.or_false,
                     hcast _ (6 + i), show ¬ (6 + i < 8) by omega]
        · have hi10 : i - 10 < 32 := by omega
          rw [hc2 i hi (by omega)]
          simp only [show 10 ≤ i by omega, show 2 ≤ i by omega, decide_true,
                     UInt32.toBitVec_and, BitVec.getLsbD_and, hm4 (i - 10) hi10,
                     show ¬ (i - 10 < 4) by omega, decide_false, Bool.and_false,
                     hcast _ (i - 2), show ¬ (i - 2 < 8) by omega, Bool.false_and,
                     hcast _ (6 + i), show ¬ (6 + i < 8) by omega, Bool.or_false]
  have e3 : (((((((c2 &&& 0x03) <<< 6) ||| ((c3 >>> 8) &&& 0x3F)).toUInt8).toUInt32 &&& 0x3F) <<< 8) |||
      (((c3 &&& 0xFF).toUInt8).toUInt32)) = c3 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, hshl _ 8 (by decide) i hi, hcast _ i]
    have h8 : (8 : UInt32).toNat = 8 := rfl
    have h6 : (6 : UInt32).toNat = 6 := rfl
    rw [h8]
    by_cases hlt8 : i < 8
    · simp only [show ¬ (8 ≤ i) by omega, decide_false, Bool.false_and, Bool.false_or,
                 hlt8, decide_true, Bool.true_and,
                 UInt32.toBitVec_and, BitVec.getLsbD_and, hm8 i hi, Bool.and_true]
    · by_cases hlt14 : i < 14
      · have hi8 : i - 8 < 32 := by omega
        simp only [show 8 ≤ i by omega, decide_true, Bool.true_and,
                   hlt8, decide_false, Bool.false_and, Bool.or_false,
                   UInt32.toBitVec_and, BitVec.getLsbD_and, hm6 (i - 8) hi8,
                   show i - 8 < 6 by omega, Bool.and_true,
                   hcast _ (i - 8), show i - 8 < 8 by omega,
                   UInt32.toBitVec_or, BitVec.getLsbD_or,
                   hshl _ 6 (by decide) (i - 8) hi8, h6, show ¬ (6 ≤ i - 8) by omega,
                   decide_false, Bool.false_and, Bool.false_or,
                   hshr c3 8 (by decide) (i - 8) hi8, h8, show 8 + (i - 8) = i by omega]
      · have hi8 : i - 8 < 32 := by omega
        rw [hc3 i hi (by omega)]
        simp only [show 8 ≤ i by omega, decide_true,
                   hlt8, decide_false, Bool.false_and, Bool.or_false,
                   UInt32.toBitVec_and, BitVec.getLsbD_and, hm6 (i - 8) hi8,
                   show ¬ (i - 8 < 6) by omega, Bool.and_false]
  rw [e0, e1, e2, e3]

/-- Pack byte `idx` of the 14-bit body (`idx ∈ [0, 7 * (n / 4) - 1]`). -/
@[inline] def pkByteAt (h : Poly) (idx : Nat) : UInt8 :=
  let g := idx / 7
  let r := idx % 7
  let c0 := Poly.coeff h (4 * g)
  let c1 := Poly.coeff h (4 * g + 1)
  let c2 := Poly.coeff h (4 * g + 2)
  let c3 := Poly.coeff h (4 * g + 3)
  let (b0, b1, b2, b3, b4, b5, b6) := pack4x14 c0 c1 c2 c3
  match r with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | _ => b6

/-- Encode Falcon / FIPS 206 public key `h` (`n` coefficients mod `12289`):
    header byte `0x00 + logn` followed by `14 * n / 8` bytes of MSB-first 14-bit coefficients. -/
def pkEncode (p : Params) (h : Poly) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := p.pkSize) fun idx =>
    if idx.val == 0 then p.headerPk
    else pkByteAt h (idx.val - 1)

theorem pkEncode_size (p : Params) (h : Poly) :
    (pkEncode p h).size = p.pkSize := by
  simp [pkEncode, ByteArray.size]

/-- Unpack coefficient `i` (`0 ≤ i < p.n`) from a validated public-key `ByteArray`. -/
@[inline] def pkCoeffAt (bs : ByteArray) (i : Nat) : UInt32 :=
  let g := i / 4
  let r := i % 4
  let off := 1 + 7 * g
  let b0 := if h : off < bs.size then bs[off]'h else 0
  let b1 := if h : off + 1 < bs.size then bs[off + 1]'h else 0
  let b2 := if h : off + 2 < bs.size then bs[off + 2]'h else 0
  let b3 := if h : off + 3 < bs.size then bs[off + 3]'h else 0
  let b4 := if h : off + 4 < bs.size then bs[off + 4]'h else 0
  let b5 := if h : off + 5 < bs.size then bs[off + 5]'h else 0
  let b6 := if h : off + 6 < bs.size then bs[off + 6]'h else 0
  let (c0, c1, c2, c3) := unpack4x14 b0 b1 b2 b3 b4 b5 b6
  match r with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | _ => c3

/-- Check that every element of `arr` is strictly `< q = 12289`. -/
def allLtQ (arr : Poly) : Bool :=
  arr.all (fun c => c < qU32)

/-- Strict canonical Falcon / FIPS 206 public-key decoder.
    Rejects wrong length, wrong header byte, or any non-canonical coefficient `≥ 12289`. -/
def pkDecode (p : Params) (bs : ByteArray) : Option Poly :=
  if _hsz : bs.size = p.pkSize then
    if hpos : 0 < bs.size then
      if bs[0]'hpos == p.headerPk then
        let h := Array.ofFn (n := p.n) fun i => pkCoeffAt bs i.val
        if allLtQ h then some h else none
      else none
    else none
  else none

theorem pkDecode_canon (p : Params) (bs : ByteArray) (h : Poly)
    (hdec : pkDecode p bs = some h) :
    Poly.IsCanonical p.n h := by
  unfold pkDecode at hdec
  split at hdec
  · split at hdec
    · split at hdec
      · dsimp only at hdec
        split at hdec
        · rename_i hall
          injection hdec with heq
          subst heq
          refine ⟨by simp, fun i hi => ?_⟩
          unfold allLtQ at hall
          rw [Array.all_eq_true] at hall
          have hlt := hall i (by simp [hi])
          simp only [Poly.coeff, Array.size_ofFn, dite_eq_left hi, Array.getElem_ofFn] at hlt ⊢
          exact UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hlt)
        · cases hdec
      · cases hdec
    · cases hdec
  · cases hdec

private theorem pkEncode_getElem (p : Params) (h : Poly) (k : Nat) (hk : k < (pkEncode p h).size) :
    (pkEncode p h)[k]'hk = if k == 0 then p.headerPk else pkByteAt h (k - 1) := by
  have hk' : k < p.pkSize := by rwa [pkEncode_size] at hk
  change (Array.ofFn (n := p.pkSize) fun idx =>
    if idx.val == 0 then p.headerPk else pkByteAt h (idx.val - 1))[k]'(by simp [hk']) = _
  simp

/-- Exact public-key encoding/decoding round-trip theorem for every canonical polynomial `h`
    when `p.n % 4 = 0` and `p.pkSize = 1 + 7 * (p.n / 4)`. -/
theorem pkDecode_pkEncode (p : Params) (h : Poly)
    (hmod4 : p.n % 4 = 0) (hpkSz : p.pkSize = 1 + 7 * (p.n / 4))
    (hcan : Poly.IsCanonical p.n h) :
    pkDecode p (pkEncode p h) = some h := by
  unfold pkDecode
  have hsz : (pkEncode p h).size = p.pkSize := pkEncode_size p h
  have hpos : 0 < (pkEncode p h).size := by rw [hsz, hpkSz]; omega
  rw [dite_eq_left hsz, dite_eq_left hpos]
  have hhdr : (pkEncode p h)[0]'hpos = p.headerPk := by
    rw [pkEncode_getElem]; rfl
  rw [hhdr, beq_self_eq_true, ite_eq_left rfl]
  have harr : (Array.ofFn (n := p.n) fun i => pkCoeffAt (pkEncode p h) i.val) = h := by
    apply Array.ext (by simp [hcan.1])
    intro i hi1 hi2
    simp only [Array.size_ofFn] at hi1
    simp only [Array.getElem_ofFn]
    have hg : i / 4 < p.n / 4 := by omega
    have h4g0 : 4 * (i / 4) < p.n := by omega
    have h4g1 : 4 * (i / 4) + 1 < p.n := by omega
    have h4g2 : 4 * (i / 4) + 2 < p.n := by omega
    have h4g3 : 4 * (i / 4) + 3 < p.n := by omega
    have hbound : ∀ r, r < 7 → 1 + 7 * (i / 4) + r < (pkEncode p h).size := by
      intro r hr; rw [hsz, hpkSz]; omega
    have hget : ∀ r (hr : r < 7),
        (pkEncode p h)[1 + 7 * (i / 4) + r]'(hbound r hr) =
          pkByteAt h (7 * (i / 4) + r) := by
      intro r hr
      rw [pkEncode_getElem]
      have hne : (1 + 7 * (i / 4) + r == 0) = false := by simp
      rw [ite_eq_right (by simp [hne])]
      congr 1; omega
    have hdiv7 : ∀ r, r < 7 → (7 * (i / 4) + r) / 7 = i / 4 ∧ (7 * (i / 4) + r) % 7 = r := by
      intro r hr
      exact ⟨by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero],
             by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    have hb0_lt : 1 + 7 * (i / 4) < (pkEncode p h).size := by simpa using hbound 0 (by omega)
    have hget0 : (pkEncode p h)[1 + 7 * (i / 4)]'hb0_lt = pkByteAt h (7 * (i / 4)) := by
      simpa using hget 0 (by omega)
    unfold pkCoeffAt
    dsimp only
    rw [dite_eq_left hb0_lt,
        dite_eq_left (hbound 1 (by omega)),
        dite_eq_left (hbound 2 (by omega)),
        dite_eq_left (hbound 3 (by omega)),
        dite_eq_left (hbound 4 (by omega)),
        dite_eq_left (hbound 5 (by omega)),
        dite_eq_left (hbound 6 (by omega))]
    rw [hget0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega)]
    have hdiv70 : (7 * (i / 4)) / 7 = i / 4 ∧ (7 * (i / 4)) % 7 = 0 := by simp
    simp only [pkByteAt, hdiv70.1, hdiv70.2,
               (hdiv7 1 (by omega)).1, (hdiv7 1 (by omega)).2,
               (hdiv7 2 (by omega)).1, (hdiv7 2 (by omega)).2,
               (hdiv7 3 (by omega)).1, (hdiv7 3 (by omega)).2,
               (hdiv7 4 (by omega)).1, (hdiv7 4 (by omega)).2,
               (hdiv7 5 (by omega)).1, (hdiv7 5 (by omega)).2,
               (hdiv7 6 (by omega)).1, (hdiv7 6 (by omega)).2]
    have hlt16 : ∀ k, k < p.n → (Poly.coeff h k).toNat < 16384 := by
      intro k hk
      have hq := hcan.2 k hk
      have hqv : q = 12289 := rfl
      omega
    have hrt := unpack4x14_pack4x14
      (Poly.coeff h (4 * (i / 4)))
      (Poly.coeff h (4 * (i / 4) + 1))
      (Poly.coeff h (4 * (i / 4) + 2))
      (Poly.coeff h (4 * (i / 4) + 3))
      (hlt16 _ h4g0) (hlt16 _ h4g1) (hlt16 _ h4g2) (hlt16 _ h4g3)
    dsimp only at hrt
    rw [hrt]
    have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hdecomp : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
    rcases hmod with hr | hr | hr | hr
    · rw [hr]; simp only [Poly.coeff, show 4 * (i / 4) = i by omega, dite_eq_left hi2]
    · rw [hr]; simp only [Poly.coeff, show 4 * (i / 4) + 1 = i by omega, dite_eq_left hi2]
    · rw [hr]; simp only [Poly.coeff, show 4 * (i / 4) + 2 = i by omega, dite_eq_left hi2]
    · rw [hr]; simp only [Poly.coeff, show 4 * (i / 4) + 3 = i by omega, dite_eq_left hi2]
  rw [harr]
  have hall : allLtQ h = true := by
    unfold allLtQ
    rw [Array.all_eq_true]
    intro i hi
    have hlt : h[i].toNat < qU32.toNat := by
      have h' := hcan.2 i (by rw [← hcan.1]; exact hi)
      have hq : qU32.toNat = q := rfl
      rw [hq]
      simpa [Poly.coeff, hi] using h'
    exact decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
  rw [ite_eq_left hall]

/-! ## 3. Golomb-Rice Compressed Signature Codec (`compEncode` / `compDecode`) -/

/-- Extract bit `k` (`0 ≤ k < 7`) of a natural number `w`. -/
@[inline] def natBit (w k : Nat) : Bool :=
  ((w / 2 ^ k) % 2) == 1

/-- Encode one signed coefficient `x ∈ [-2047, 2047]` into exact Falcon Golomb-Rice bits
    (MSB-first): `[sign, b6, b5, b4, b3, b2, b1, b0, 0^k, 1]`. -/
def encodeCoeffBits (x : Int32) : Option (List Bool) :=
  let xi := x.toInt
  if xi < -2047 || xi > 2047 then none
  else
    let neg := xi < 0
    let w := xi.natAbs
    let low := w % 128
    let high := w / 128
    some (neg :: natBit low 6 :: natBit low 5 :: natBit low 4 :: natBit low 3 ::
          natBit low 2 :: natBit low 1 :: natBit low 0 ::
          (List.replicate high false ++ [true]))

/-- Encode a list of signed coefficients into concatenated Golomb-Rice bits. -/
def encodeVecBits : List Int32 → Option (List Bool)
  | [] => some []
  | x :: xs =>
    match encodeCoeffBits x, encodeVecBits xs with
    | some bx, some bxs => some (bx ++ bxs)
    | _, _ => none

/-- Pack 8 MSB-first booleans into one `UInt8`. -/
@[inline] def packByte8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : UInt8 :=
  (if b7 then 128 else 0) + (if b6 then 64 else 0) +
  (if b5 then 32 else 0)  + (if b4 then 16 else 0) +
  (if b3 then 8 else 0)   + (if b2 then 4 else 0)  +
  (if b1 then 2 else 0)   + (if b0 then 1 else 0)

/-- Unpack one `UInt8` MSB-first into 8 booleans. -/
@[inline] def unpackByte8 (b : UInt8) : List Bool :=
  let v := b.toNat
  [natBit v 7, natBit v 6, natBit v 5, natBit v 4,
   natBit v 3, natBit v 2, natBit v 1, natBit v 0]

private theorem unpackByte8_packByte8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) :
    unpackByte8 (packByte8 b7 b6 b5 b4 b3 b2 b1 b0) = [b7, b6, b5, b4, b3, b2, b1, b0] := by
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;>
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-- Pack a bit list whose length is a multiple of 8 into a list of bytes. -/
def packBitsToBytes : List Bool → List UInt8
  | b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
    packByte8 b7 b6 b5 b4 b3 b2 b1 b0 :: packBitsToBytes rest
  | _ => []

/-- Unpack a list of bytes into MSB-first booleans. -/
def unpackBytesToBits : List UInt8 → List Bool
  | [] => []
  | b :: bs => unpackByte8 b ++ unpackBytesToBits bs

private theorem packBitsToBytes_length (bits : List Bool) (k : Nat) (h : bits.length = 8 * k) :
    (packBitsToBytes bits).length = k := by
  induction k generalizing bits with
  | zero =>
    cases bits with
    | nil => rfl
    | cons _ _ => simp at h
  | succ k ih =>
    match bits with
    | b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      simp only [List.length_cons] at h
      simp only [packBitsToBytes, List.length_cons]
      have hrest : rest.length = 8 * k := by omega
      rw [ih rest hrest]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp at h; try omega

private theorem unpackBytesToBits_packBitsToBytes (bits : List Bool) (k : Nat)
    (h : bits.length = 8 * k) :
    unpackBytesToBits (packBitsToBytes bits) = bits := by
  induction k generalizing bits with
  | zero =>
    cases bits with
    | nil => rfl
    | cons _ _ => simp at h
  | succ k ih =>
    match bits with
    | b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      simp only [List.length_cons] at h
      simp only [packBitsToBytes, unpackBytesToBits, unpackByte8_packByte8,
                 List.cons_append, List.nil_append]
      rw [ih rest (by omega)]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp at h; try omega

/-- Count leading `false` bits until the terminating `true` bit (unary Golomb quotient). -/
def readUnary : List Bool → Nat → Option (Nat × List Bool)
  | [], _ => none
  | true :: rest, acc => some (acc, rest)
  | false :: rest, acc => readUnary rest (acc + 1)

private theorem readUnary_replicate (k acc : Nat) (tail : List Bool) :
    readUnary (List.replicate k false ++ true :: tail) acc = some (acc + k, tail) := by
  induction k generalizing acc with
  | zero => simp [readUnary]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, readUnary]
    rw [ih (acc + 1), show acc + 1 + k = acc + (k + 1) by omega]

/-- Reconstruct a 7-bit unsigned integer from 7 MSB-first booleans. -/
@[inline] def bitsToLow7 (b6 b5 b4 b3 b2 b1 b0 : Bool) : Nat :=
  (if b6 then 64 else 0) + (if b5 then 32 else 0) + (if b4 then 16 else 0) +
  (if b3 then 8 else 0)  + (if b2 then 4 else 0)  + (if b1 then 2 else 0) +
  (if b0 then 1 else 0)

private theorem bitsToLow7_natBit (w : Nat) (hw : w < 128) :
    bitsToLow7 (natBit w 6) (natBit w 5) (natBit w 4) (natBit w 3)
      (natBit w 2) (natBit w 1) (natBit w 0) = w := by
  have hite : ∀ (x c : Nat), (if (x % 2 == 1) = true then c else 0) = (x % 2) * c := fun x c => by
    by_cases h : x % 2 = 1
    · simp [h]
    · have h0 : x % 2 = 0 := by omega
      simp [h0]
  unfold bitsToLow7 natBit
  simp only [hite]
  have h0 : (2 : Nat) ^ 0 = 1 := rfl
  have h1 : (2 : Nat) ^ 1 = 2 := rfl
  have h2 : (2 : Nat) ^ 2 = 4 := rfl
  have h3 : (2 : Nat) ^ 3 = 8 := rfl
  have h4 : (2 : Nat) ^ 4 = 16 := rfl
  have h5 : (2 : Nat) ^ 5 = 32 := rfl
  have h6 : (2 : Nat) ^ 6 = 64 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6]
  omega

/-- Decode one Golomb-Rice coefficient from MSB-first bit stream.
    Rejects truncated stream, `|x| > 2047` (`high > 15`), and non-canonical `-0`! -/
def decodeCoeffBits : List Bool → Option (Int32 × List Bool)
  | neg :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
    match readUnary rest 0 with
    | none => none
    | some (high, tail) =>
      if high > 15 then none
      else
        let low := bitsToLow7 b6 b5 b4 b3 b2 b1 b0
        let w := high * 128 + low
        if neg && w == 0 then none
        else
          let xi : Int := if neg then -(w : Int) else (w : Int)
          some (Int32.ofInt xi, tail)
  | _ => none

private theorem decodeCoeffBits_encodeCoeffBits (x : Int32) (cb tail : List Bool)
    (henc : encodeCoeffBits x = some cb) :
    decodeCoeffBits (cb ++ tail) = some (x, tail) := by
  unfold encodeCoeffBits at henc
  dsimp only at henc
  by_cases hbad : x.toInt < -2047 || x.toInt > 2047
  · rw [ite_eq_left hbad] at henc; cases henc
  · rw [ite_eq_right hbad] at henc
    injection henc with hcb
    subst hcb
    have hrange : -2047 ≤ x.toInt ∧ x.toInt ≤ 2047 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      omega
    have hw_le : x.toInt.natAbs ≤ 2047 := by omega
    have hhi_le : x.toInt.natAbs / 128 ≤ 15 := by omega
    have hlow_lt : x.toInt.natAbs % 128 < 128 := Nat.mod_lt _ (by decide)
    simp only [List.cons_append, List.append_assoc, List.nil_append, decodeCoeffBits]
    rw [readUnary_replicate (x.toInt.natAbs / 128) 0 tail, Nat.zero_add]
    dsimp only
    have hnotgt : ¬ (x.toInt.natAbs / 128 > 15) := by omega
    rw [ite_eq_right hnotgt, bitsToLow7_natBit _ hlow_lt]
    have hw_eq : x.toInt.natAbs / 128 * 128 + x.toInt.natAbs % 128 = x.toInt.natAbs := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod x.toInt.natAbs 128
    rw [hw_eq]
    have hnotneg0 : (decide (x.toInt < 0) && (x.toInt.natAbs == 0)) = false := by
      by_cases hlt : x.toInt < 0
      · have hnz : x.toInt.natAbs ≠ 0 := by omega
        simp [hlt, hnz]
      · simp [hlt]
    rw [ite_eq_right (by simp [hnotneg0])]
    have hxi : (if decide (x.toInt < 0) = true then -(x.toInt.natAbs : Int) else (x.toInt.natAbs : Int)) =
        x.toInt := by
      by_cases hlt : x.toInt < 0
      · simp [hlt]; omega
      · simp [hlt]; omega
    rw [hxi, Int32.ofInt_toInt]

/-- Decode exactly `n` Golomb-Rice coefficients from a bit stream. -/
def decodeVecBits : Nat → List Bool → Option (List Int32 × List Bool)
  | 0, bits => some ([], bits)
  | k + 1, bits =>
    match decodeCoeffBits bits with
    | none => none
    | some (x, rest) =>
      match decodeVecBits k rest with
      | none => none
      | some (xs, tail) => some (x :: xs, tail)

private theorem decodeVecBits_encodeVecBits (xs : List Int32) (vb tail : List Bool)
    (henc : encodeVecBits xs = some vb) :
    decodeVecBits xs.length (vb ++ tail) = some (xs, tail) := by
  induction xs generalizing vb with
  | nil =>
    unfold encodeVecBits at henc
    injection henc with hvb
    subst hvb
    rfl
  | cons x xs ih =>
    unfold encodeVecBits at henc
    cases hx : encodeCoeffBits x with
    | none => rw [hx] at henc; cases henc
    | some bx =>
      cases hxs : encodeVecBits xs with
      | none => rw [hx, hxs] at henc; cases henc
      | some bxs =>
        rw [hx, hxs] at henc
        injection henc with hvb
        subst hvb
        simp only [List.length_cons, decodeVecBits, List.append_assoc]
        rw [decodeCoeffBits_encodeCoeffBits x bx (bxs ++ tail) hx]
        dsimp only
        rw [ih bxs hxs]

/-- Branchless constant-time pre-check for Golomb-Rice compression: returns `0xFFFFFFFFFFFFFFFF`
    iff every `x ∈ s2` satisfies `|x| ≤ 2047` and the exact compressed bitstream length
    `∑ (9 + (|x| >>> 7))` is `≤ 8 * maxLen`, else `0`. Never runs variable-length unary loops
    or exits early on secret coefficients. -/
def compCanEncodeMaskCt (maxLen : Nat) (s2 : Array Int32) : UInt64 :=
  Id.run do
    let mut rangeOk : UInt64 := 0xFFFFFFFFFFFFFFFF
    let mut totalBits : UInt64 := 0
    let mut overflow : UInt64 := 0
    for i in [0:s2.size] do
      let u : UInt32 := (if h : i < s2.size then s2[i]'h else 0).toUInt32
      let negMask : UInt32 := (0 : UInt32) - (u >>> (31 : UInt32))
      let mag : UInt32 := (u ^^^ negMask) - negMask
      let inRange := ultMask64 mag.toUInt64 (2048 : UInt64)
      rangeOk := rangeOk &&& inRange
      let coeffBits : UInt64 := (9 : UInt64) + ((mag >>> (7 : UInt32)).toUInt64 &&& inRange)
      let next := totalBits + coeffBits
      overflow := overflow ||| ultMask64 next totalBits
      totalBits := next
    let maxBits : UInt64 := (8 * maxLen).toUInt64
    let lenOk := ~~~(ultMask64 maxBits totalBits)
    return rangeOk &&& lenOk &&& (~~~overflow)

/-- Constant-time boolean pre-check for Golomb-Rice compression. -/
@[inline] def compCanEncodeCt (n maxLen : Nat) (s2 : Array Int32) : Bool :=
  if s2.size != n then false
  else compCanEncodeMaskCt maxLen s2 == 0xFFFFFFFFFFFFFFFF

/-- Falcon / FIPS 206 Golomb-Rice compression of signed vector `s2` (`s2.size = n`)
    into an exact `maxLen`-byte zero-padded buffer. Runs the constant-time range and
    bit-length pre-check (`compCanEncodeMaskCt`) FIRST so variable-length unary bit
    packing (`encodeVecBits`/`encodeCoeffBits`) is NEVER executed on rejected candidates. -/
def compEncode (n maxLen : Nat) (s2 : Array Int32) : Option ByteArray :=
  if s2.size != n then none
  else if compCanEncodeMaskCt maxLen s2 != 0xFFFFFFFFFFFFFFFF then none
  else
    match encodeVecBits s2.toList with
    | none => none
    | some bits =>
      let totalBits := 8 * maxLen
      if bits.length > totalBits then none
      else
        let padded := bits ++ List.replicate (totalBits - bits.length) false
        some (ByteArray.mk (packBitsToBytes padded).toArray)

/-- Strict canonical Falcon / FIPS 206 Golomb-Rice decompression from an exact `maxLen`-byte buffer.
    Rejects wrong length, truncated code, `|x| > 2047`, `-0`, and ANY non-zero trailing padding bit! -/
def compDecode (n maxLen : Nat) (buf : ByteArray) : Option (Array Int32) :=
  if buf.size != maxLen then none
  else
    let bits := unpackBytesToBits buf.data.toList
    match decodeVecBits n bits with
    | none => none
    | some (xs, rem) =>
      if rem.all (· == false) then some xs.toArray else none

theorem compEncode_size (n maxLen : Nat) (s2 : Array Int32) (out : ByteArray)
    (henc : compEncode n maxLen s2 = some out) :
    out.size = maxLen := by
  unfold compEncode at henc
  split at henc
  · cases henc
  · split at henc
    · cases henc
    · cases hvb : encodeVecBits s2.toList with
      | none => rw [hvb] at henc; cases henc
      | some bits =>
        rw [hvb] at henc
        dsimp only at henc
        split at henc
        · cases henc
        · rename_i hle
          injection henc with hout
          subst hout
          simp only [ByteArray.size, List.size_toArray]
          apply packBitsToBytes_length
          simp only [List.length_append, List.length_replicate]
          omega

private theorem all_false_replicate (m : Nat) :
    (List.replicate m false).all (· == false) = true := by
  induction m with
  | zero => rfl
  | succ m _ => simp [List.replicate_succ]

/-- Exact Golomb-Rice compression round-trip theorem:
    whenever `compEncode n maxLen s2 = some out`, `compDecode n maxLen out = some s2`. -/
theorem compDecode_compEncode (n maxLen : Nat) (s2 : Array Int32) (out : ByteArray)
    (henc : compEncode n maxLen s2 = some out) :
    compDecode n maxLen out = some s2 := by
  have houtSz := compEncode_size n maxLen s2 out henc
  unfold compEncode at henc
  by_cases hsz : s2.size ≠ n
  · have hne : (s2.size != n) = true := by simp [hsz]
    rw [ite_eq_left hne] at henc; cases henc
  · have hszEq : s2.size = n := Classical.byContradiction hsz
    have hne : (s2.size != n) = false := by simp [hszEq]
    rw [ite_eq_right (by simp [hne])] at henc
    by_cases hct : (compCanEncodeMaskCt maxLen s2 != 0xFFFFFFFFFFFFFFFF) = true
    · rw [ite_eq_left hct] at henc; cases henc
    · rw [ite_eq_right hct] at henc
      cases hvb : encodeVecBits s2.toList with
      | none => rw [hvb] at henc; cases henc
      | some bits =>
        rw [hvb] at henc
        dsimp only at henc
        by_cases hgt : bits.length > 8 * maxLen
        · rw [ite_eq_left hgt] at henc; cases henc
        · rw [ite_eq_right hgt] at henc
          injection henc with hout
          unfold compDecode
          rw [ite_eq_right (by simp [houtSz])]
          subst hout
          have hlen : (bits ++ List.replicate (8 * maxLen - bits.length) false).length = 8 * maxLen := by
            simp only [List.length_append, List.length_replicate]; omega
          rw [show (ByteArray.mk (packBitsToBytes (bits ++ List.replicate (8 * maxLen - bits.length) false)).toArray).data.toList =
              packBitsToBytes (bits ++ List.replicate (8 * maxLen - bits.length) false) by simp]
          rw [unpackBytesToBits_packBitsToBytes _ maxLen hlen]
          dsimp only
          have hnEq : s2.toList.length = n := by simpa [Array.length_toList] using hszEq
          rw [← hnEq, decodeVecBits_encodeVecBits s2.toList bits _ hvb]
          dsimp only
          rw [ite_eq_left (all_false_replicate _)]

/-! ## 4. Full Signature Envelope (`sigEncode` / `sigDecode`) -/

/-- Encode FIPS 206 / Falcon padded signature: `[0x30 + logn] || nonce(40 B) || comp(s2)`. -/
def sigEncode (p : Params) (nonce : ByteArray) (s2 : Array Int32) : Option ByteArray :=
  if nonce.size != nonceSize then none
  else
    match compEncode p.n p.compLen s2 with
    | none => none
    | some comp =>
      let hdr := ByteArray.mk #[p.headerSig]
      some (hdr ++ nonce ++ comp)

/-- Decode FIPS 206 / Falcon padded signature with strict length, header, and canonicality checks. -/
def sigDecode (p : Params) (sig : ByteArray) : Option (ByteArray × Array Int32) :=
  if hsz : sig.size = p.sigMax then
    if hmin : 1 + nonceSize ≤ sig.size then
      if sig[0]'(by omega) == p.headerSig then
        let nonce := sig.extract 1 (1 + nonceSize)
        let comp := sig.extract (1 + nonceSize) p.sigMax
        match compDecode p.n p.compLen comp with
        | none => none
        | some s2 => some (nonce, s2)
      else none
    else none
  else none

theorem sigEncode_size (p : Params) (nonce : ByteArray) (s2 : Array Int32) (sig : ByteArray)
    (hp : 1 + nonceSize ≤ p.sigMax)
    (henc : sigEncode p nonce s2 = some sig) :
    sig.size = p.sigMax := by
  unfold sigEncode at henc
  split at henc
  · cases henc
  · rename_i hns
    have hnsEq : nonce.size = nonceSize := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hns; exact hns
    cases hc : compEncode p.n p.compLen s2 with
    | none => rw [hc] at henc; cases henc
    | some comp =>
      rw [hc] at henc
      injection henc with hsig
      subst hsig
      have hcsz := compEncode_size p.n p.compLen s2 comp hc
      have hhdr : (ByteArray.mk #[p.headerSig]).size = 1 := rfl
      rw [ByteArray.size_append, ByteArray.size_append, hhdr, hnsEq, hcsz]
      unfold Params.compLen
      omega

private theorem decodeVecBits_length (k : Nat) (bits : List Bool) (xs : List Int32) (rem : List Bool)
    (h : decodeVecBits k bits = some (xs, rem)) :
    xs.length = k := by
  induction k generalizing bits xs rem with
  | zero =>
    unfold decodeVecBits at h
    injection h with hp
    have := congrArg Prod.fst hp; subst this; rfl
  | succ k ih =>
    unfold decodeVecBits at h
    cases h1 : decodeCoeffBits bits with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨x, rest⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : decodeVecBits k rest with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨xs', tail⟩
        rw [h2] at h
        dsimp only at h
        injection h with hp
        have := congrArg Prod.fst hp; subst this
        simp [ih _ _ _ h2]

theorem sigDecode_s2_size (p : Params) (sig nonce : ByteArray) (s2 : Array Int32)
    (hdec : sigDecode p sig = some (nonce, s2)) :
    nonce.size = nonceSize ∧ s2.size = p.n := by
  unfold sigDecode at hdec
  by_cases hsz : sig.size = p.sigMax
  · rw [dite_eq_left hsz] at hdec
    by_cases hmin : 1 + nonceSize ≤ sig.size
    · rw [dite_eq_left hmin] at hdec
      by_cases hhdr : (sig[0]'(by omega) == p.headerSig) = true
      · rw [ite_eq_left hhdr] at hdec
        dsimp only at hdec
        cases hc : compDecode p.n p.compLen (sig.extract (1 + nonceSize) p.sigMax) with
        | none => rw [hc] at hdec; cases hdec
        | some s2' =>
          rw [hc] at hdec
          injection hdec with hpair
          have hn := congrArg Prod.fst hpair
          have hs := congrArg Prod.snd hpair
          subst hn hs
          refine ⟨by simp [ByteArray.size_extract]; omega, ?_⟩
          unfold compDecode at hc
          by_cases hcsz : ((sig.extract (1 + nonceSize) p.sigMax).size != p.compLen) = true
          · rw [ite_eq_left hcsz] at hc; cases hc
          · rw [ite_eq_right hcsz] at hc
            dsimp only at hc
            cases hd : decodeVecBits p.n (unpackBytesToBits (sig.extract (1 + nonceSize) p.sigMax).data.toList) with
            | none => rw [hd] at hc; cases hc
            | some pair =>
              rw [hd] at hc
              dsimp only at hc
              by_cases hall : (pair.2.all (· == false)) = true
              · rw [ite_eq_left hall] at hc
                injection hc with hs2
                subst hs2
                simpa using decodeVecBits_length p.n _ pair.1 pair.2 hd
              · rw [ite_eq_right hall] at hc; cases hc
      · rw [ite_eq_right hhdr] at hdec; cases hdec
    · rw [dite_eq_right hmin] at hdec; cases hdec
  · rw [dite_eq_right hsz] at hdec; cases hdec

end Cryptix.CertiFNDSA.Codec
