import Cryptix.CertiWHIR.Blake2b512Air
import Cryptix.CertiBlake2b.P3Bridge
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound

/-!
# Soundness & RFC 7693 Refinement Proofs for `Cryptix.CertiWHIR.Blake2b512Air`

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 refinement proofs establishing that
the `4`-row LSB-banked `20`-column `Blake2b512Chip` AIR (`26` half-rounds = `416` base rows per
compression) refines RFC 7693 `BLAKE2b-512` compression (`Cryptix.CertiFRI.P3.Blake2b.compress`
and `Cryptix.CertiBlake2b.compress`) EXACTLY for ALL inputs:

1. **Virtual Constant Lookup Table Soundness (Zero Preprocessed Trees):**
   - `xorLutTriple_sound`: for EVERY macro-row index `g : Nat` and `j : Fin 16`, the algebraic
     triple `xorLutTriple (bitsOfNat g) j` is an exact byte-XOR triple `(u, v, u ^^^ v)` with
     `u, v, u ^^^ v < 256`.
   - `carry4Table_sound`: whenever `carry4TableResiduals` vanish on `s_T = 1`, each carry sum
     `c_r = b_{2r} + b_{2r+1} ∈ {0, 1, 2}`.
2. **64-Bit Modular Arithmetic & Rotation Gadget Refinement:**
   - `add3_carry_sound` & `add2_carry_sound`: exact `UInt64` modular addition from derived
     degree-1 carries in `{0, 1, 2}` / `{0, 1}`.
   - `u64OfBytes_xor_rotR_byte` (`rotr32`, `rotr24`, `rotr16`) & `rotr63_split7_sound`:
     exact `Blake2b.rotR64` bit-level refinement for all 4 RFC 7693 rotations.
   - `gCall_refines_mix`: any valid `s_G = 1` macro-row refines RFC 7693 `Blake2b.mix`!
3. **26-Half-Round Compression Refinement (`blake2b512Air_refines_compress`):**
   - `b2Init_refines_initCompressState`, `halfRound_col_refines_roundCol`,
     `halfRound_diag_refines_roundDiag`, `b2Fin_refines_finalizeCompress`.
   - `blake2b512Air_refines_compress` & `blake2b512Air_refines_certiBlake2b`: end-to-end exact
     equality with `Cryptix.CertiFRI.P3.Blake2b.compress` and `Cryptix.CertiBlake2b.compress`!
4. **Hypercube Routing Kernel Soundness (`eqSucc_bool`, `eqPiA_bool`, `eqPiC_bool`,
   `eqPiB_bool`, `eqPiD_bool`):** exact Kronecker-delta refinement of `(π_a, π_b, π_c, π_d)`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Blake2b512AirSound

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Field Inverse Constants, `fieldOfNat`, and Byte-Word Helpers -/

private theorem inv2Base_mul_two_exec :
    inv2Base.mul (Goldilocks.ofNat 2) = Goldilocks.one := by decide

private theorem inv2_32Base_mul_exec :
    inv2_32Base.mul (Goldilocks.ofNat (2 ^ 32)) = Goldilocks.one := by decide

theorem toZMod_inv2Base_mul_two :
    Goldilocks.toZMod inv2Base * (2 : GoldilocksField) = 1 := by
  have h := congrArg Goldilocks.toZMod inv2Base_mul_two_exec
  rw [gl_toZMod_mul, toZMod_ofNat, gl_toZMod_one] at h
  simpa using h

theorem toZMod_inv2_32Base_mul :
    Goldilocks.toZMod inv2_32Base * ((2 ^ 32 : Nat) : GoldilocksField) = 1 := by
  have h := congrArg Goldilocks.toZMod inv2_32Base_mul_exec
  rw [gl_toZMod_mul, toZMod_ofNat, gl_toZMod_one] at h
  exact h

theorem toZMod_fieldOfNatBits : ∀ (bits n : Nat), n < 2 ^ bits →
    Goldilocks.toZMod (fieldOfNatBits (F := Goldilocks) bits n) = (n : GoldilocksField)
  | 0, n, hn => by
    have h0 : n = 0 := by simp at hn; omega
    subst h0
    exact Goldilocks.toZMod_zero
  | bits + 1, n, hn => by
    unfold fieldOfNatBits
    have hhalf : n / 2 < 2 ^ bits := by rw [pow_succ] at hn; omega
    have ih := toZMod_fieldOfNatBits bits (n / 2) hhalf
    split_ifs with heven
    · rw [Goldilocks.toZMod_add, ih]
      have hnat : n = n / 2 + n / 2 := by omega
      conv_rhs => rw [hnat]
      rw [Nat.cast_add]
    · rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, ih, Goldilocks.toZMod_one]
      have hnat : n = n / 2 + n / 2 + 1 := by omega
      conv_rhs => rw [hnat]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]

theorem toZMod_fieldOfNat (n : Nat) :
    Goldilocks.toZMod (fieldOfNat (F := Goldilocks) n) = (n : GoldilocksField) := by
  unfold fieldOfNat
  refine toZMod_fieldOfNatBits (Nat.log2 n + 1) n ?_
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

/-- Low 32-bit natural number from 8 bytes `b : Fin 8 → Nat`. -/
def lo32Nat (b : Fin 8 → Nat) : Nat :=
  b 0 + 256 * b 1 + 65536 * b 2 + 16777216 * b 3

/-- High 32-bit natural number from 8 bytes `b : Fin 8 → Nat`. -/
def hi32Nat (b : Fin 8 → Nat) : Nat :=
  b 4 + 256 * b 5 + 65536 * b 6 + 16777216 * b 7

/-- Full 64-bit natural number from 8 bytes `b : Fin 8 → Nat`. -/
def wordNat (b : Fin 8 → Nat) : Nat :=
  lo32Nat b + 2 ^ 32 * hi32Nat b

/-- Little-endian `UInt64` assembled from 8 bytes. -/
def u64OfBytes (b : Fin 8 → Nat) : UInt64 :=
  UInt64.ofNat (wordNat b)

/-- Little-endian `UInt64` assembled from two 32-bit halves `(lo, hi)`. -/
def u64OfHalves (lo hi : Nat) : UInt64 :=
  UInt64.ofNat (lo + 2 ^ 32 * hi)

/-- Extract byte `j : Fin 8` of a `UInt64` as a `Nat < 256`. -/
def byteOfU64 (w : UInt64) (j : Fin 8) : Nat :=
  ((w >>> (8 * j.val).toUInt64) &&& 0xFF).toNat

theorem byteOfU64_lt (w : UInt64) (j : Fin 8) : byteOfU64 w j < 256 := by
  unfold byteOfU64
  rw [UInt64.toNat_and]
  have h255 : (0xFF : UInt64).toNat = 255 := rfl
  rw [h255, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem lo32Nat_lt (b : Fin 8 → Nat) (hb : ∀ j, b j < 256) : lo32Nat b < 2 ^ 32 := by
  unfold lo32Nat
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  omega

theorem hi32Nat_lt (b : Fin 8 → Nat) (hb : ∀ j, b j < 256) : hi32Nat b < 2 ^ 32 := by
  unfold hi32Nat
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  omega

theorem wordNat_lt (b : Fin 8 → Nat) (hb : ∀ j, b j < 256) : wordNat b < 2 ^ 64 := by
  unfold wordNat
  have hlo := lo32Nat_lt b hb
  have hhi := hi32Nat_lt b hb
  omega

theorem u64OfBytes_toNat (b : Fin 8 → Nat) (hb : ∀ j, b j < 256) :
    (u64OfBytes b).toNat = wordNat b := by
  unfold u64OfBytes
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (wordNat_lt b hb)

theorem u64OfHalves_toNat (lo hi : Nat) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    (u64OfHalves lo hi).toNat = lo + 2 ^ 32 * hi := by
  unfold u64OfHalves
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u64OfBytes_byte (b : Fin 8 → Nat) (hb : ∀ j, b j < 256) (j : Fin 8) :
    ((u64OfBytes b).toNat / 2 ^ (8 * j.val)) % 256 = b j := by
  rw [u64OfBytes_toNat b hb]
  unfold wordNat lo32Nat hi32Nat
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  fin_cases j
  · change (_ / 1) % 256 = b 0; omega
  · change (_ / 256) % 256 = b 1; omega
  · change (_ / 65536) % 256 = b 2; omega
  · change (_ / 16777216) % 256 = b 3; omega
  · change (_ / 4294967296) % 256 = b 4; omega
  · change (_ / 1099511627776) % 256 = b 5; omega
  · change (_ / 281474976710656) % 256 = b 6; omega
  · change (_ / 72057594037927936) % 256 = b 7; omega

theorem u64OfBytes_testBit (b : Fin 8 → Nat) (hb : ∀ j, b j < 256) (k : Nat) (hk : k < 64) :
    (u64OfBytes b).toNat.testBit k = (b ⟨k / 8, by omega⟩).testBit (k % 8) := by
  have hbyte := u64OfBytes_byte b hb ⟨k / 8, by omega⟩
  dsimp only at hbyte
  have hlt8 : k % 8 < 8 := Nat.mod_lt k (by decide)
  rw [← hbyte, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hlt8, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1
  omega

theorem u64OfBytes_byteOfU64 (w : UInt64) : u64OfBytes (byteOfU64 w) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · rw [u64OfBytes_testBit _ (byteOfU64_lt w) k hk]
    unfold byteOfU64
    have hshift : ((8 * (k / 8)).toUInt64).toNat % 64 = 8 * (k / 8) := by
      have h1 : 8 * (k / 8) < 64 := by omega
      show (8 * (k / 8) % 2 ^ 64) % 64 = 8 * (k / 8)
      omega
    rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
      decide_eq_true (Nat.mod_lt k (by decide)), Bool.true_and,
      UInt64.toNat_shiftRight, hshift, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
    congr 1
    omega
  · have h1 : (u64OfBytes (byteOfU64 w)).toNat < 2 ^ k :=
      lt_of_lt_of_le (u64OfBytes (byteOfU64 w)).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : w.toNat < 2 ^ k :=
      lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem toZMod_lo32 (u : Fin 8 → Goldilocks) (b : Fin 8 → Nat)
    (hu : ∀ j, Goldilocks.toZMod (u j) = (b j : GoldilocksField)) :
    Goldilocks.toZMod (lo32 u) = (lo32Nat b : GoldilocksField) := by
  unfold lo32 lo32Nat
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, hu]
  push_cast
  ring

theorem toZMod_hi32 (u : Fin 8 → Goldilocks) (b : Fin 8 → Nat)
    (hu : ∀ j, Goldilocks.toZMod (u j) = (b j : GoldilocksField)) :
    Goldilocks.toZMod (hi32 u) = (hi32Nat b : GoldilocksField) := by
  unfold hi32 hi32Nat
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, hu]
  push_cast
  ring

/-! ## 2. Virtual Constant Tables Soundness: `ByteXorLut(2^16)` & `Carry4Lut(81)` (§1.7) -/

private theorem bit_xor_field (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a : GoldilocksField) + (b : GoldilocksField) -
      (1 + 1 : GoldilocksField) * (a : GoldilocksField) * (b : GoldilocksField) =
    ((a ^^^ b : Nat) : GoldilocksField) := by
  interval_cases a <;> interval_cases b <;> decide

private theorem bit_xor_const_field (c a : Nat) (hc : c ≤ 1) (ha : a ≤ 1) :
    (if c == 1 then (1 : GoldilocksField) - (a : GoldilocksField) else (a : GoldilocksField)) =
    ((c ^^^ a : Nat) : GoldilocksField) := by
  interval_cases c <;> interval_cases a <;> decide

private theorem xor_of_8bits (a b : Fin 8 → Nat) (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) :
    let val (f : Fin 8 → Nat) : Nat :=
      f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7
    val a ^^^ val b = val (fun i => a i ^^^ b i) := by
  dsimp only
  have hbit : ∀ (f : Fin 8 → Nat), (∀ i, f i ≤ 1) → ∀ k,
      (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7).testBit k =
        if h : k < 8 then decide (f ⟨k, h⟩ = 1) else false := by
    intro f hf k
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
    have h4 := hf 4; have h5 := hf 5; have h6 := hf 6; have h7 := hf 7
    by_cases hk : k < 8
    · simp only [hk, ↓reduceDIte]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      interval_cases k
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 1 % 2 = 1) = decide (f 0 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 2 % 2 = 1) = decide (f 1 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 4 % 2 = 1) = decide (f 2 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 8 % 2 = 1) = decide (f 3 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 16 % 2 = 1) = decide (f 4 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 32 % 2 = 1) = decide (f 5 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 64 % 2 = 1) = decide (f 6 = 1); congr 1; congr 1; omega
      · change decide ((f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 + 128 * f 7) / 128 % 2 = 1) = decide (f 7 = 1); congr 1; congr 1; omega
    · simp only [hk, ↓reduceDIte]
      have hle : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)
      exact Nat.testBit_lt_two_pow (by omega)
  have hxor_le : ∀ i, a i ^^^ b i ≤ 1 := fun i => by
    have h1 := ha i; have h2 := hb i
    interval_cases (a i) <;> interval_cases (b i) <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, hbit a ha k, hbit b hb k, hbit (fun i => a i ^^^ b i) hxor_le k]
  by_cases hk : k < 8
  · simp only [hk, ↓reduceDIte]
    have h1 := ha ⟨k, hk⟩; have h2 := hb ⟨k, hk⟩
    generalize a ⟨k, hk⟩ = x at h1 ⊢
    generalize b ⟨k, hk⟩ = y at h2 ⊢
    interval_cases x <;> interval_cases y <;> decide
  · simp [hk]

/-- **Algebraic `ByteXorLut(2^16)` Unconditional Soundness (`whir-d2-interface-spec.md` §1.7):**
For EVERY macro-row index `g : Nat` (encoded as Boolean bits `xHi[0..11]`) and EVERY `j : Fin 16`,
`xorLutTriple xHi j` evaluates to a genuine byte-XOR triple `(u, v, u ^^^ v)` with `u, v, u ^^^ v < 256`! -/
theorem xorLutTriple_sound (g : Nat) (xHi : Array Goldilocks)
    (hx : ∀ k < 12, Goldilocks.toZMod (xHi.getD k 0) = (((g >>> k) % 2 : Nat) : GoldilocksField))
    (j : Fin 16) :
    let uN := (g >>> 4) &&& 0xFF
    let vN := ((g &&& 0xF) <<< 4) ||| j.val
    let (u, v, w) := xorLutTriple xHi j
    uN < 256 ∧ vN < 256 ∧ (uN ^^^ vN) < 256 ∧
    u = Goldilocks.ofNat uN ∧ v = Goldilocks.ofNat vN ∧ w = Goldilocks.ofNat (uN ^^^ vN) := by
  let a : Fin 8 → Nat := fun i => (g >>> (4 + i.val)) % 2
  let b : Fin 8 → Nat := fun i =>
    if i.val < 4 then (j.val >>> i.val) % 2 else (g >>> (i.val - 4)) % 2
  have ha : ∀ i, a i ≤ 1 := fun i => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hb : ∀ i, b i ≤ 1 := fun i => by
    dsimp [b]; split_ifs <;> exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hu_eq : (g >>> 4) &&& 0xFF =
      a 0 + 2 * a 1 + 4 * a 2 + 8 * a 3 + 16 * a 4 + 32 * a 5 + 64 * a 6 + 128 * a 7 := by
    apply Nat.eq_of_testBit_eq; intro k
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    have h4 := ha 4; have h5 := ha 5; have h6 := ha 6; have h7 := ha 7
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow]
    by_cases hk : k < 8
    · rw [decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have ha0 : a 0 = g / 16 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha1 : a 1 = g / 32 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha2 : a 2 = g / 64 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha3 : a 3 = g / 128 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha4 : a 4 = g / 256 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha5 : a 5 = g / 512 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha6 : a 6 = g / 1024 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      have ha7 : a 7 = g / 2048 % 2 := by simp [a, Nat.shiftRight_eq_div_pow]
      interval_cases k <;>
        (congr 1; congr 1; rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; omega)
    · rw [decide_eq_false hk, Bool.false_and]
      symm
      have hle : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)
      exact Nat.testBit_lt_two_pow (by omega)
  have hv_eq : ((g &&& 0xF) <<< 4) ||| j.val =
      b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6 + 128 * b 7 := by
    have hj : j.val < 16 := j.isLt
    have hb0 : b 0 = j.val % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb1 : b 1 = j.val / 2 % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb2 : b 2 = j.val / 4 % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb3 : b 3 = j.val / 8 % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb4 : b 4 = g % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb5 : b 5 = g / 2 % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb6 : b 6 = g / 4 % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hb7 : b 7 = g / 8 % 2 := by simp [b, Nat.shiftRight_eq_div_pow]
    have hor_eq : ((g &&& 0xF) <<< 4) ||| j.val = 16 * (g % 16) + j.val := by
      have hmask : g &&& 0xF = g % 16 := by
        rw [show (0xF : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [hmask]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk4 : k < 4
      · have hge : ¬ (4 ≤ k) := by omega
        rw [decide_eq_false hge, Bool.false_and, Bool.false_or,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        interval_cases k <;> (congr 1; congr 1; omega)
      · have hge : 4 ≤ k := by omega
        have hle4 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        have hjlt : j.val < 2 ^ k := by omega
        rw [decide_eq_true hge, Bool.true_and, Nat.testBit_lt_two_pow hjlt, Bool.or_false,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ k = 16 * 2 ^ (k - 4) := by
          have hk4' : k = 4 + (k - 4) := by omega
          conv_lhs => rw [hk4', pow_add]
          rfl
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv16 : (16 * (g % 16) + j.val) / 16 = g % 16 := by omega
        rw [hdiv16]
    rw [hor_eq, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    omega
  have hu_lt : (g >>> 4) &&& 0xFF < 256 := by
    rw [hu_eq]
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    have h4 := ha 4; have h5 := ha 5; have h6 := ha 6; have h7 := ha 7
    omega
  have hv_lt : ((g &&& 0xF) <<< 4) ||| j.val < 256 := by
    rw [hv_eq]
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
    omega
  have hw_eq : ((g >>> 4) &&& 0xFF) ^^^ (((g &&& 0xF) <<< 4) ||| j.val) =
      (a 0 ^^^ b 0) + 2 * (a 1 ^^^ b 1) + 4 * (a 2 ^^^ b 2) + 8 * (a 3 ^^^ b 3) +
      16 * (a 4 ^^^ b 4) + 32 * (a 5 ^^^ b 5) + 64 * (a 6 ^^^ b 6) + 128 * (a 7 ^^^ b 7) := by
    rw [hu_eq, hv_eq]
    exact xor_of_8bits a b ha hb
  have hw_lt : ((g >>> 4) &&& 0xFF) ^^^ (((g &&& 0xF) <<< 4) ||| j.val) < 256 := by
    rw [hw_eq]
    have hx_le : ∀ i, a i ^^^ b i ≤ 1 := fun i => by
      have h1 := ha i; have h2 := hb i
      interval_cases (a i) <;> interval_cases (b i) <;> decide
    have h0 := hx_le 0; have h1 := hx_le 1; have h2 := hx_le 2; have h3 := hx_le 3
    have h4 := hx_le 4; have h5 := hx_le 5; have h6 := hx_le 6; have h7 := hx_le 7
    omega
  refine ⟨hu_lt, hv_lt, hw_lt, ?_, ?_, ?_⟩
  · apply toZMod_injective
    dsimp only
    rw [toZMod_ofNat, hu_eq]
    have ha0 : a 0 = (g >>> 4) % 2 := rfl
    have ha1 : a 1 = (g >>> 5) % 2 := rfl
    have ha2 : a 2 = (g >>> 6) % 2 := rfl
    have ha3 : a 3 = (g >>> 7) % 2 := rfl
    have ha4 : a 4 = (g >>> 8) % 2 := rfl
    have ha5 : a 5 = (g >>> 9) % 2 := rfl
    have ha6 : a 6 = (g >>> 10) % 2 := rfl
    have ha7 : a 7 = (g >>> 11) % 2 := rfl
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      hx 4 (by decide), hx 5 (by decide), hx 6 (by decide), hx 7 (by decide),
      hx 8 (by decide), hx 9 (by decide), hx 10 (by decide), hx 11 (by decide)]
    push_cast
    ring
  · apply toZMod_injective
    dsimp only
    rw [toZMod_ofNat, hv_eq]
    have hb0 : b 0 = (j.val >>> 0) % 2 := rfl
    have hb1 : b 1 = (j.val >>> 1) % 2 := rfl
    have hb2 : b 2 = (j.val >>> 2) % 2 := rfl
    have hb3 : b 3 = (j.val >>> 3) % 2 := rfl
    have hb4 : b 4 = (g >>> 0) % 2 := rfl
    have hb5 : b 5 = (g >>> 1) % 2 := rfl
    have hb6 : b 6 = (g >>> 2) % 2 := rfl
    have hb7 : b 7 = (g >>> 3) % 2 := rfl
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    have hj_split : j.val =
        (j.val >>> 0) % 2 + 2 * ((j.val >>> 1) % 2) +
        4 * ((j.val >>> 2) % 2) + 8 * ((j.val >>> 3) % 2) := by
      have hj := j.isLt
      simp only [Nat.shiftRight_eq_div_pow]
      omega
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat,
      hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide)]
    conv_lhs => rw [hj_split]
    push_cast
    ring
  · apply toZMod_injective
    dsimp only
    rw [toZMod_ofNat, hw_eq]
    have hbc : ∀ k (hk : k < 4),
        Goldilocks.toZMod (if (j.val >>> k) % 2 == 1 then (1 : Goldilocks) - xHi.getD (4 + k) 0
          else xHi.getD (4 + k) 0) =
        ((a ⟨k, by omega⟩ ^^^ b ⟨k, by omega⟩ : Nat) : GoldilocksField) := by
      intro k hk
      have hc_le : (j.val >>> k) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have ha_le : (g >>> (4 + k)) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hcomm : ((j.val >>> k) % 2) ^^^ ((g >>> (4 + k)) % 2) =
          a ⟨k, by omega⟩ ^^^ b ⟨k, by omega⟩ := by
        dsimp only [a, b]
        simp only [hk, ↓reduceIte, Nat.xor_comm]
      rw [← hcomm, ← bit_xor_const_field _ _ hc_le ha_le]
      cases h1 : ((j.val >>> k) % 2 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hx (4 + k) (by omega)]
      · simp only [↓reduceIte, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, hx (4 + k) (by omega)]
    have hbv : ∀ k (hk : k < 4),
        Goldilocks.toZMod (xHi.getD (8 + k) 0 + xHi.getD k 0 -
            ((1 : Goldilocks) + 1) * xHi.getD (8 + k) 0 * xHi.getD k 0) =
        ((a ⟨4 + k, by omega⟩ ^^^ b ⟨4 + k, by omega⟩ : Nat) : GoldilocksField) := by
      intro k hk
      have ha_le : (g >>> (8 + k)) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hb_le : (g >>> k) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_mul,
        Goldilocks.toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_one,
        hx (8 + k) (by omega), hx k (by omega), bit_xor_field _ _ ha_le hb_le]
      congr 1
      dsimp only [a, b]
      have hnot : ¬ (4 + k < 4) := by omega
      simp only [hnot, ↓reduceIte]
      have h1 : 4 + (4 + k) = 8 + k := by omega
      have h2 : 4 + k - 4 = k := by omega
      rw [h1, h2]
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat]
    rw [hbc 0 (by decide), hbc 1 (by decide), hbc 2 (by decide), hbc 3 (by decide),
      hbv 0 (by decide), hbv 1 (by decide), hbv 2 (by decide), hbv 3 (by decide)]
    push_cast
    ring

/-- **`Carry4Lut(81)` Unconditional Soundness (`whir-d2-interface-spec.md` §1.7 & §2.2):**
Whenever `carry4TableResiduals w` vanish on an `s_Lut` table row (`selT w = 1 ∧ selSubLut w = 1`),
all 8 witness bits `w 1 0..7` are Boolean (`0` or `1`), so each pair sum
`c_r = b_{2r} + b_{2r+1} ∈ {0, 1, 2}`! -/
theorem carry4Table_sound (w : MacroRow Goldilocks) (hsT : selT w = 1) (hsLut : selSubLut w = 1)
    (h : ∀ r ∈ carry4TableResiduals w, r = Goldilocks.zero) :
    ∀ r : Fin 4,
      let b0 := w 1 ⟨2 * r.val, by omega⟩
      let b1 := w 1 ⟨2 * r.val + 1, by omega⟩
      (b0 = 0 ∨ b0 = 1) ∧ (b1 = 0 ∨ b1 = 1) ∧
      ∃ c : Nat, c ≤ 2 ∧ Goldilocks.toZMod (b0 + b1) = (c : GoldilocksField) := by
  have hbit : ∀ k : Fin 8, w 1 ⟨k.val, by omega⟩ = 0 ∨ w 1 ⟨k.val, by omega⟩ = 1 := fun k => by
    have hk : (selT w * selSubLut w) * w 1 ⟨k.val, by omega⟩ * (w 1 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
      h _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    have hz := congrArg Goldilocks.toZMod hk
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
      Goldilocks.toZMod_one, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsT,
      (toZMod_eq_one_iff _).mpr hsLut, one_mul, one_mul] at hz
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact Or.inl ((toZMod_eq_zero_iff _).mp h0)
    · exact Or.inr ((toZMod_eq_one_iff _).mp (sub_eq_zero.mp h1))
  intro r
  have h0 := hbit ⟨2 * r.val, by omega⟩
  have h1 := hbit ⟨2 * r.val + 1, by omega⟩
  refine ⟨h0, h1, ?_⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact ⟨0, by decide, by rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; simp⟩
  · exact ⟨1, by decide, by
      rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; simp⟩
  · exact ⟨1, by decide, by
      rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]; simp⟩
  · exact ⟨2, by decide, by
      rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_one]; norm_num⟩

/-! ## 3. Exact 64-Bit Modular Addition & Rotation Gadget Refinement (§1.5) -/

/-- **`add3` Carry Soundness:** If `cLo, cHi ∈ {0, 1, 2}` satisfy the derived degree-1 carry
equations in `GoldilocksField`, then `u64OfBytes out = u64OfBytes a + u64OfBytes b + u64OfHalves xLo xHi`. -/
theorem add3_carry_sound (a b out : Fin 8 → Nat) (xLo xHi cLo cHi : Nat)
    (ha : ∀ j, a j < 256) (hb : ∀ j, b j < 256) (hout : ∀ j, out j < 256)
    (hxLo : xLo < 2 ^ 32) (hxHi : xHi < 2 ^ 32)
    (hcLo : cLo ≤ 2) (hcHi : cHi ≤ 2)
    (hEqLo : ((lo32Nat a : GoldilocksField) + (lo32Nat b : GoldilocksField) + (xLo : GoldilocksField) -
        (lo32Nat out : GoldilocksField)) * Goldilocks.toZMod inv2_32Base = (cLo : GoldilocksField))
    (hEqHi : ((hi32Nat a : GoldilocksField) + (hi32Nat b : GoldilocksField) + (xHi : GoldilocksField) +
        (cLo : GoldilocksField) - (hi32Nat out : GoldilocksField)) * Goldilocks.toZMod inv2_32Base =
        (cHi : GoldilocksField)) :
    u64OfBytes out = u64OfBytes a + u64OfBytes b + u64OfHalves xLo xHi := by
  have hp_big : 4 * 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hloA := lo32Nat_lt a ha; have hloB := lo32Nat_lt b hb; have hloO := lo32Nat_lt out hout
  have hhiA := hi32Nat_lt a ha; have hhiB := hi32Nat_lt b hb; have hhiO := hi32Nat_lt out hout
  have hmulLo : ((lo32Nat a + lo32Nat b + xLo : Nat) : GoldilocksField) =
      ((lo32Nat out + cLo * 2 ^ 32 : Nat) : GoldilocksField) := by
    have h := congrArg (· * ((2 ^ 32 : Nat) : GoldilocksField)) hEqLo
    rw [mul_assoc, toZMod_inv2_32Base_mul, mul_one] at h
    push_cast
    linear_combination h
  have hnatLo : lo32Nat a + lo32Nat b + xLo = lo32Nat out + cLo * 2 ^ 32 := by
    have hv := congrArg ZMod.val hmulLo
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hmulHi : ((hi32Nat a + hi32Nat b + xHi + cLo : Nat) : GoldilocksField) =
      ((hi32Nat out + cHi * 2 ^ 32 : Nat) : GoldilocksField) := by
    have h := congrArg (· * ((2 ^ 32 : Nat) : GoldilocksField)) hEqHi
    rw [mul_assoc, toZMod_inv2_32Base_mul, mul_one] at h
    push_cast
    linear_combination h
  have hnatHi : hi32Nat a + hi32Nat b + xHi + cLo = hi32Nat out + cHi * 2 ^ 32 := by
    have hv := congrArg ZMod.val hmulHi
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hnat64 : wordNat a + wordNat b + (xLo + 2 ^ 32 * xHi) = wordNat out + cHi * 2 ^ 64 := by
    unfold wordNat
    omega
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat out hout, UInt64.toNat_add, UInt64.toNat_add,
    u64OfBytes_toNat a ha, u64OfBytes_toNat b hb, u64OfHalves_toNat xLo xHi hxLo hxHi]
  rw [Nat.mod_add_mod, hnat64, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (wordNat_lt out hout)]

/-- **`add2` Carry Soundness:** Specialization of `add3_carry_sound` with `x = 0` and binary carries
`cLo, cHi ≤ 1`. -/
theorem add2_carry_sound (a b out : Fin 8 → Nat) (cLo cHi : Nat)
    (ha : ∀ j, a j < 256) (hb : ∀ j, b j < 256) (hout : ∀ j, out j < 256)
    (hcLo : cLo ≤ 1) (hcHi : cHi ≤ 1)
    (hEqLo : ((lo32Nat a : GoldilocksField) + (lo32Nat b : GoldilocksField) -
        (lo32Nat out : GoldilocksField)) * Goldilocks.toZMod inv2_32Base = (cLo : GoldilocksField))
    (hEqHi : ((hi32Nat a : GoldilocksField) + (hi32Nat b : GoldilocksField) +
        (cLo : GoldilocksField) - (hi32Nat out : GoldilocksField)) * Goldilocks.toZMod inv2_32Base =
        (cHi : GoldilocksField)) :
    u64OfBytes out = u64OfBytes a + u64OfBytes b := by
  have h3 := add3_carry_sound a b out 0 0 cLo cHi ha hb hout (by decide) (by decide)
    (by omega) (by omega) (by simpa using hEqLo) (by simpa using hEqHi)
  have h0 : u64OfHalves 0 0 = 0 := by decide
  rw [h0, UInt64.add_zero] at h3
  exact h3

/-- Byte-wise XOR lifts to 64-bit `UInt64` XOR. -/
theorem u64OfBytes_xor (a b c : Fin 8 → Nat)
    (ha : ∀ j, a j < 256) (hb : ∀ j, b j < 256) (hc : ∀ j, c j < 256)
    (hxor : ∀ j : Fin 8, c j = a j ^^^ b j) :
    u64OfBytes c = u64OfBytes a ^^^ u64OfBytes b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · rw [u64OfBytes_testBit c hc k hk, UInt64.toNat_xor, Nat.testBit_xor,
      u64OfBytes_testBit a ha k hk, u64OfBytes_testBit b hb k hk, hxor, Nat.testBit_xor]
  · have h1 : (u64OfBytes c).toNat < 2 ^ k :=
      lt_of_lt_of_le (u64OfBytes c).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (u64OfBytes a ^^^ u64OfBytes b).toNat < 2 ^ k :=
      lt_of_lt_of_le (u64OfBytes a ^^^ u64OfBytes b).toNat_lt
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem rotR64_testBit (x : UInt64) (n : Nat) (hn0 : 0 < n) (hn : n < 64)
    (k : Nat) (hk : k < 64) :
    (Blake2b.rotR64 x n.toUInt64).toNat.testBit k = x.toNat.testBit ((k + n) % 64) := by
  unfold Blake2b.rotR64
  have hnto : n.toUInt64.toNat = n := by
    show n % 2 ^ 64 = n; omega
  have h64sub : (64 - n.toUInt64).toNat = 64 - n := by
    have hle : n.toUInt64 ≤ (64 : UInt64) := UInt64.le_iff_toNat_le.mpr (by rw [hnto]; exact le_of_lt hn)
    rw [UInt64.toNat_sub_of_le _ _ hle, hnto]
    rfl
  rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    hnto, h64sub, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 64 - n < 64),
    Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hlt : k + n < 64
  · have hge : ¬ (64 - n ≤ k) := by omega
    rw [decide_eq_false hge, Bool.false_and, Bool.or_false, Nat.mod_eq_of_lt hlt]
  · have hge : 64 - n ≤ k := by omega
    have hhi : x.toNat < 2 ^ (k + n) :=
      lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ k + n))
    rw [Nat.testBit_lt_two_pow hhi, Bool.false_or, decide_eq_true hge, Bool.true_and]
    congr 1; omega

/-- **Byte-Aligned XOR-Rotate Soundness (`rotr32`, `rotr24`, `rotr16`):**
For `shiftBytes ∈ {2, 3, 4}` (rotations `16, 24, 32` bits), if
`out ((j + (8 - shiftBytes)) % 8) = a j ^^^ b j` for all `j : Fin 8`, then
`u64OfBytes out = Blake2b.rotR64 (u64OfBytes a ^^^ u64OfBytes b) (8 * shiftBytes).toUInt64`! -/
theorem u64OfBytes_xor_rotR_byte (a b out : Fin 8 → Nat) (shiftBytes : Nat)
    (hs0 : 0 < shiftBytes) (hs : shiftBytes < 8)
    (ha : ∀ j, a j < 256) (hb : ∀ j, b j < 256) (hout : ∀ j, out j < 256)
    (hrot : ∀ j : Fin 8, out ⟨(j.val + (8 - shiftBytes)) % 8, Nat.mod_lt _ (by decide)⟩ = a j ^^^ b j) :
    u64OfBytes out = Blake2b.rotR64 (u64OfBytes a ^^^ u64OfBytes b) (8 * shiftBytes).toUInt64 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · rw [u64OfBytes_testBit out hout k hk,
      rotR64_testBit _ (8 * shiftBytes) (by omega) (by omega) k hk,
      UInt64.toNat_xor, Nat.testBit_xor,
      u64OfBytes_testBit a ha _ (Nat.mod_lt _ (by decide)),
      u64OfBytes_testBit b hb _ (Nat.mod_lt _ (by decide))]
    let j : Fin 8 := ⟨((k + 8 * shiftBytes) % 64) / 8, by omega⟩
    have hj_idx : (⟨(j.val + (8 - shiftBytes)) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
        ⟨k / 8, by omega⟩ := by
      ext; dsimp [j]; omega
    have hrem : ((k + 8 * shiftBytes) % 64) % 8 = k % 8 := by omega
    rw [← hj_idx, hrot j, Nat.testBit_xor, hrem]
  · have h1 : (u64OfBytes out).toNat < 2 ^ k :=
      lt_of_lt_of_le (u64OfBytes out).toNat_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ k))
    have h2 : (Blake2b.rotR64 (u64OfBytes a ^^^ u64OfBytes b) (8 * shiftBytes).toUInt64).toNat < 2 ^ k :=
      lt_of_lt_of_le (Blake2b.rotR64 (u64OfBytes a ^^^ u64OfBytes b) (8 * shiftBytes).toUInt64).toNat_lt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ k))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- **`rotr63` (`rotl1`) `split7` Exact Bit-Level Soundness (`whir-d2-interface-spec.md` §1.5):**
Whenever `b1, c2, b2` are bytes (`< 256`), `t[0..7]` are Boolean (`≤ 1`), and for every `j : Fin 8`:
`((b2 j - t[(j+7)%8]) * INV_2 + 128 * t[j]) = b1[j] ^^^ c2[j]` in `GoldilocksField`,
then `u64OfBytes b2 = Blake2b.rotR64 (u64OfBytes b1 ^^^ u64OfBytes c2) 63` UNIQUELY! -/
theorem rotr63_split7_sound (b1 c2 b2 t : Fin 8 → Nat)
    (hb1 : ∀ j, b1 j < 256) (hc2 : ∀ j, c2 j < 256) (hb2 : ∀ j, b2 j < 256)
    (ht : ∀ j, t j ≤ 1)
    (hsplit : ∀ j : Fin 8,
      ((b2 j : GoldilocksField) - (t ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ : GoldilocksField)) *
          Goldilocks.toZMod inv2Base +
        (128 : GoldilocksField) * (t j : GoldilocksField) =
      ((b1 j ^^^ c2 j : Nat) : GoldilocksField)) :
    u64OfBytes b2 = Blake2b.rotR64 (u64OfBytes b1 ^^^ u64OfBytes c2) 63 := by
  have hp_big : 1024 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hbyte_eq : ∀ j : Fin 8,
      b2 j + 256 * t j = 2 * (b1 j ^^^ c2 j) + t ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ := by
    intro j
    have h2 := congrArg (· * (2 : GoldilocksField)) (hsplit j)
    have hlhs : ((b2 j + 256 * t j : Nat) : GoldilocksField) =
        ((2 * (b1 j ^^^ c2 j) + t ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ : Nat) : GoldilocksField) := by
      have hmul : ((b2 j : GoldilocksField) -
          (t ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ : GoldilocksField)) *
          Goldilocks.toZMod inv2Base * 2 =
          (b2 j : GoldilocksField) -
            (t ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ : GoldilocksField) := by
        rw [mul_assoc, toZMod_inv2Base_mul_two, mul_one]
      push_cast
      linear_combination h2 - hmul
    have hxor_lt : b1 j ^^^ c2 j < 256 := by
      have h1 := hb1 j; have h2' := hc2 j
      exact Nat.xor_lt_two_pow (n := 8) h1 h2'
    have hlt1 : b2 j + 256 * t j < Goldilocks.order := by
      have := hb2 j; have := ht j; omega
    have hlt2 : 2 * (b1 j ^^^ c2 j) + t ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ < Goldilocks.order := by
      have := ht ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩; omega
    have hv := congrArg ZMod.val hlhs
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact hv
  -- Extract exact bit-0 (`t[(j+7)%8]`), bits 1..7 (`b1^c2` low 7 bits), and bit-7 (`t[j]`)
  have ht_eq : ∀ j : Fin 8, t j = (b1 j ^^^ c2 j) / 128 := by
    intro j
    have he := hbyte_eq j
    have hb2j := hb2 j
    have htp := ht ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
    have htj := ht j
    omega
  have hb2_mod : ∀ j : Fin 8,
      b2 j = 2 * ((b1 j ^^^ c2 j) % 128) + (b1 ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ ^^^
        c2 ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩) / 128 := by
    intro j
    have he := hbyte_eq j
    rw [ht_eq j, ht_eq ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩] at he
    omega
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · rw [u64OfBytes_testBit b2 hb2 k hk,
      show (63 : UInt64) = (63 : Nat).toUInt64 from rfl,
      rotR64_testBit _ 63 (by decide) (by decide) k hk,
      UInt64.toNat_xor, Nat.testBit_xor,
      u64OfBytes_testBit b1 hb1 _ (Nat.mod_lt _ (by decide)),
      u64OfBytes_testBit c2 hc2 _ (Nat.mod_lt _ (by decide)),
      ← Nat.testBit_xor]
    let j : Fin 8 := ⟨k / 8, by omega⟩
    rw [hb2_mod j]
    have hxor_lt : ∀ i : Fin 8, b1 i ^^^ c2 i < 256 := fun i =>
      Nat.xor_lt_two_pow (n := 8) (hb1 i) (hc2 i)
    by_cases hrem0 : k % 8 = 0
    · rw [hrem0]
      have hidx : (⟨((k + 63) % 64) / 8, by omega⟩ : Fin 8) =
          ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ := by
        ext; dsimp [j]; omega
      have hrem7 : ((k + 63) % 64) % 8 = 7 := by omega
      rw [hidx, hrem7, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hlt := hxor_lt ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
      simp only [Nat.pow_zero, Nat.div_one, show 2 ^ 7 = 128 by decide]
      congr 1; congr 1; omega
    · have hidx : (⟨((k + 63) % 64) / 8, by omega⟩ : Fin 8) = j := by
        ext; dsimp [j]; omega
      have hrem' : ((k + 63) % 64) % 8 = k % 8 - 1 := by omega
      rw [hidx, hrem']
      have h1 : k % 8 < 8 := Nat.mod_lt k (by decide)
      have hprev_lt : (b1 ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ ^^^
          c2 ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩) / 128 ≤ 1 := by
        have := hxor_lt ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩; omega
      have hmod_lt : (b1 j ^^^ c2 j) % 128 < 128 := Nat.mod_lt _ (by decide)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hk1 : k % 8 = (k % 8 - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
      have hdiv2 : (2 * ((b1 j ^^^ c2 j) % 128) +
          (b1 ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩ ^^^
            c2 ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩) / 128) / (2 * 2 ^ (k % 8 - 1)) =
          ((b1 j ^^^ c2 j) % 128) / 2 ^ (k % 8 - 1) := by
        rw [← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [hdiv2]
      have hlt2 : 2 ^ (k % 8 - 1) ∣ 128 := by
        rw [show (128 : Nat) = 2 ^ 7 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hpow_pos : 0 < 2 ^ (k % 8 - 1) := Nat.pos_of_ne_zero (by positivity)
      have hq : ((b1 j ^^^ c2 j) % 128) / 2 ^ (k % 8 - 1) % 2 =
          (b1 j ^^^ c2 j) / 2 ^ (k % 8 - 1) % 2 := by
        have hlt7 : k % 8 - 1 < 7 := by omega
        have h1' : ((b1 j ^^^ c2 j) % 2 ^ 7).testBit (k % 8 - 1) =
            (b1 j ^^^ c2 j).testBit (k % 8 - 1) := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hlt7, Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h1'
        have h1'' : ((b1 j ^^^ c2 j) % 128 / 2 ^ (k % 8 - 1) % 2 = 1) ↔
            ((b1 j ^^^ c2 j) / 2 ^ (k % 8 - 1) % 2 = 1) := by
          simpa [show (2 ^ 7 : Nat) = 128 by decide] using h1'
        omega
      rw [hq]
  · have h1 : (u64OfBytes b2).toNat < 2 ^ k :=
      lt_of_lt_of_le (u64OfBytes b2).toNat_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ k))
    have h2 : (Blake2b.rotR64 (u64OfBytes b1 ^^^ u64OfBytes c2) 63).toNat < 2 ^ k :=
      lt_of_lt_of_le (Blake2b.rotR64 (u64OfBytes b1 ^^^ u64OfBytes c2) 63).toNat_lt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ k))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ## 4. Full Quarter-Round `G` Refinement (`gCall_refines_mix`) -/

/-- Byte-valued view of a base-field byte vector `u : Fin 8 → Goldilocks`:
`∀ j, u j = Goldilocks.ofNat (bytes j) ∧ bytes j < 256`. -/
def IsByteWord (u : Fin 8 → Goldilocks) (bytes : Fin 8 → Nat) : Prop :=
  ∀ j : Fin 8, bytes j < 256 ∧ Goldilocks.toZMod (u j) = (bytes j : GoldilocksField)

/-- Witnessed validity of one `s_G = 1` macro-row **conditioned on** `ByteXorLut` & `Carry4Lut`
LogUp-GKR bus membership (all 32 `TAG_XOR` lookups genuine byte-XORs and `TAG_CARRY4` in `{0, 1, 2}^4`).
Proves exact algebraic refinement of one quarter-round `G` to `Blake2b.mix` given those bus bindings. -/
structure ValidGCallRow (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks)
    (aIn bIn cIn dIn a2 b2 c2 d2 : Fin 8 → Nat) (xLo xHi yLo yHi : Nat) : Type where
  sel_g    : selG w = 1
  air_zero : ∀ r ∈ gCallResiduals inv2_32Base w sIn, r = Goldilocks.zero
  -- Input/output byte word bindings
  h_aIn    : IsByteWord sIn.aIn aIn
  h_bIn    : IsByteWord sIn.bIn bIn
  h_cIn    : IsByteWord sIn.cIn cIn
  h_dIn    : IsByteWord sIn.dIn dIn
  h_a2     : IsByteWord (gA2 w) a2
  h_b2     : IsByteWord (gB2 w) b2
  h_c2     : IsByteWord (gC2 w) c2
  h_d2     : IsByteWord (gD2 w) d2
  -- Message words from `TAG_MSG_PAIR` (`< 2^32` each)
  h_xLo    : xLo < 2 ^ 32 ∧ Goldilocks.toZMod (gXLo w) = (xLo : GoldilocksField)
  h_xHi    : xHi < 2 ^ 32 ∧ Goldilocks.toZMod (gXHi w) = (xHi : GoldilocksField)
  h_yLo    : yLo < 2 ^ 32 ∧ Goldilocks.toZMod (gYLo w) = (yLo : GoldilocksField)
  h_yHi    : yHi < 2 ^ 32 ∧ Goldilocks.toZMod (gYHi w) = (yHi : GoldilocksField)
  -- Internal intermediate byte words certified by `TAG_XOR` ∈ `ByteXorLut(2^16)`
  a1       : Fin 8 → Nat
  d1       : Fin 8 → Nat
  c1       : Fin 8 → Nat
  b1       : Fin 8 → Nat
  h_a1     : IsByteWord (gA1 w) a1
  h_d1     : IsByteWord (gD1 w) d1
  h_c1     : IsByteWord (gC1 w) c1
  h_b1     : IsByteWord (gB1 w) b1
  h_xor1   : ∀ j : Fin 8, d1 ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ = dIn j ^^^ a1 j
  h_xor2   : ∀ j : Fin 8, b1 ⟨(j.val + 5) % 8, Nat.mod_lt _ (by decide)⟩ = bIn j ^^^ c1 j
  h_xor3   : ∀ j : Fin 8, d2 ⟨(j.val + 6) % 8, Nat.mod_lt _ (by decide)⟩ = d1 j ^^^ a2 j
  h_xor4   : ∀ j : Fin 8,
    (Goldilocks.toZMod (gB2 w j) -
      Goldilocks.toZMod (gSplitT w ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩)) *
      Goldilocks.toZMod inv2Base +
    (128 : GoldilocksField) * Goldilocks.toZMod (gSplitT w j) = ((b1 j ^^^ c2 j : Nat) : GoldilocksField)
  -- `add3` carries certified in `{0, 1, 2}^4` by `TAG_CARRY4` ∈ `Carry4Lut(81)`
  cLo1     : Nat
  cHi1     : Nat
  cLo3     : Nat
  cHi3     : Nat
  h_cLo1   : cLo1 ≤ 2 ∧ Goldilocks.toZMod (computeGCarries inv2_32Base w sIn).cLo1 = (cLo1 : GoldilocksField)
  h_cHi1   : cHi1 ≤ 2 ∧ Goldilocks.toZMod (computeGCarries inv2_32Base w sIn).cHi1 = (cHi1 : GoldilocksField)
  h_cLo3   : cLo3 ≤ 2 ∧ Goldilocks.toZMod (computeGCarries inv2_32Base w sIn).cLo3 = (cLo3 : GoldilocksField)
  h_cHi3   : cHi3 ≤ 2 ∧ Goldilocks.toZMod (computeGCarries inv2_32Base w sIn).cHi3 = (cHi3 : GoldilocksField)

/-- **Exact Quarter-Round `G` Refinement Theorem:**
Every valid `s_G = 1` macro-row computes the EXACT RFC 7693 `Blake2b.mix` quarter-round! -/
theorem gCall_refines_mix {w : MacroRow Goldilocks} {sIn : ShiftIn Goldilocks}
    {aIn bIn cIn dIn a2 b2 c2 d2 : Fin 8 → Nat} {xLo xHi yLo yHi : Nat}
    (hv : ValidGCallRow w sIn aIn bIn cIn dIn a2 b2 c2 d2 xLo xHi yLo yHi) :
    (u64OfBytes a2, u64OfBytes b2, u64OfBytes c2, u64OfBytes d2) =
      Blake2b.mix (u64OfBytes aIn) (u64OfBytes bIn) (u64OfBytes cIn) (u64OfBytes dIn)
        (u64OfHalves xLo xHi) (u64OfHalves yLo yHi) := by
  -- Extract binary carry & split7 bit constraints from `hv.air_zero`
  have hboolOf : ∀ x : Goldilocks, selG w * x * (x - 1) = Goldilocks.zero →
      ∃ n : Nat, n ≤ 1 ∧ Goldilocks.toZMod x = (n : GoldilocksField) := fun x hx => by
    have hz := congrArg Goldilocks.toZMod hx
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
      Goldilocks.toZMod_one, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hv.sel_g, one_mul] at hz
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact ⟨0, by decide, by simpa using h0⟩
    · exact ⟨1, by decide, by simpa using sub_eq_zero.mp h1⟩
  have hmem := hv.air_zero
  obtain ⟨cLo2, hcLo2_le, hcLo2_eq⟩ :=
    hboolOf (computeGCarries inv2_32Base w sIn).cLo2 (hmem _ (by simp [gCallResiduals]))
  obtain ⟨cHi2, hcHi2_le, hcHi2_eq⟩ :=
    hboolOf (computeGCarries inv2_32Base w sIn).cHi2 (hmem _ (by simp [gCallResiduals]))
  obtain ⟨cLo4, hcLo4_le, hcLo4_eq⟩ :=
    hboolOf (computeGCarries inv2_32Base w sIn).cLo4 (hmem _ (by simp [gCallResiduals]))
  obtain ⟨cHi4, hcHi4_le, hcHi4_eq⟩ :=
    hboolOf (computeGCarries inv2_32Base w sIn).cHi4 (hmem _ (by simp [gCallResiduals]))
  have ht_ex : ∀ j : Fin 8, ∃ n : Nat, n ≤ 1 ∧ Goldilocks.toZMod (gSplitT w j) = (n : GoldilocksField) :=
    fun j => hboolOf _ (hmem _ (by
      unfold gCallResiduals; dsimp only
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))
  choose t ht_le ht_eq using ht_ex
  -- Step 1: a1 = aIn + bIn + x, d1 = rotr32(dIn ^ a1)
  have hStep1A : u64OfBytes hv.a1 = u64OfBytes aIn + u64OfBytes bIn + u64OfHalves xLo xHi := by
    refine add3_carry_sound aIn bIn hv.a1 xLo xHi hv.cLo1 hv.cHi1
      (fun j => (hv.h_aIn j).1) (fun j => (hv.h_bIn j).1) (fun j => (hv.h_a1 j).1)
      hv.h_xLo.1 hv.h_xHi.1 hv.h_cLo1.1 hv.h_cHi1.1 ?_ ?_
    · have h := hv.h_cLo1.2
      unfold computeGCarries at h
      dsimp only at h
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_add,
        toZMod_lo32 _ _ (fun j => (hv.h_aIn j).2),
        toZMod_lo32 _ _ (fun j => (hv.h_bIn j).2),
        hv.h_xLo.2,
        toZMod_lo32 _ _ (fun j => (hv.h_a1 j).2)] at h
      exact h
    · have h := hv.h_cHi1.2
      have hlo := hv.h_cLo1.2
      unfold computeGCarries at h hlo
      dsimp only at h hlo
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_add, Goldilocks.toZMod_add,
        toZMod_hi32 _ _ (fun j => (hv.h_aIn j).2),
        toZMod_hi32 _ _ (fun j => (hv.h_bIn j).2),
        hv.h_xHi.2, hlo,
        toZMod_hi32 _ _ (fun j => (hv.h_a1 j).2)] at h
      exact h
  have hStep1D : u64OfBytes hv.d1 = Blake2b.rotR64 (u64OfBytes dIn ^^^ u64OfBytes hv.a1) 32 :=
    u64OfBytes_xor_rotR_byte dIn hv.a1 hv.d1 4 (by decide) (by decide)
      (fun j => (hv.h_dIn j).1) (fun j => (hv.h_a1 j).1) (fun j => (hv.h_d1 j).1) hv.h_xor1
  -- Step 2: c1 = cIn + d1, b1 = rotr24(bIn ^ c1)
  have hStep2C : u64OfBytes hv.c1 = u64OfBytes cIn + u64OfBytes hv.d1 := by
    refine add2_carry_sound cIn hv.d1 hv.c1 cLo2 cHi2
      (fun j => (hv.h_cIn j).1) (fun j => (hv.h_d1 j).1) (fun j => (hv.h_c1 j).1)
      hcLo2_le hcHi2_le ?_ ?_
    · unfold computeGCarries at hcLo2_eq; dsimp only at hcLo2_eq
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        toZMod_lo32 _ _ (fun j => (hv.h_cIn j).2),
        toZMod_lo32 _ _ (fun j => (hv.h_d1 j).2),
        toZMod_lo32 _ _ (fun j => (hv.h_c1 j).2)] at hcLo2_eq
      exact hcLo2_eq
    · unfold computeGCarries at hcHi2_eq hcLo2_eq; dsimp only at hcHi2_eq hcLo2_eq
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_add,
        toZMod_hi32 _ _ (fun j => (hv.h_cIn j).2),
        toZMod_hi32 _ _ (fun j => (hv.h_d1 j).2), hcLo2_eq,
        toZMod_hi32 _ _ (fun j => (hv.h_c1 j).2)] at hcHi2_eq
      exact hcHi2_eq
  have hStep2B : u64OfBytes hv.b1 = Blake2b.rotR64 (u64OfBytes bIn ^^^ u64OfBytes hv.c1) 24 :=
    u64OfBytes_xor_rotR_byte bIn hv.c1 hv.b1 3 (by decide) (by decide)
      (fun j => (hv.h_bIn j).1) (fun j => (hv.h_c1 j).1) (fun j => (hv.h_b1 j).1) hv.h_xor2
  -- Step 3: a2 = a1 + b1 + y, d2 = rotr16(d1 ^ a2)
  have hStep3A : u64OfBytes a2 = u64OfBytes hv.a1 + u64OfBytes hv.b1 + u64OfHalves yLo yHi := by
    refine add3_carry_sound hv.a1 hv.b1 a2 yLo yHi hv.cLo3 hv.cHi3
      (fun j => (hv.h_a1 j).1) (fun j => (hv.h_b1 j).1) (fun j => (hv.h_a2 j).1)
      hv.h_yLo.1 hv.h_yHi.1 hv.h_cLo3.1 hv.h_cHi3.1 ?_ ?_
    · have h := hv.h_cLo3.2
      unfold computeGCarries at h; dsimp only at h
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_add,
        toZMod_lo32 _ _ (fun j => (hv.h_a1 j).2),
        toZMod_lo32 _ _ (fun j => (hv.h_b1 j).2),
        hv.h_yLo.2,
        toZMod_lo32 _ _ (fun j => (hv.h_a2 j).2)] at h
      exact h
    · have h := hv.h_cHi3.2
      have hlo := hv.h_cLo3.2
      unfold computeGCarries at h hlo; dsimp only at h hlo
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_add, Goldilocks.toZMod_add,
        toZMod_hi32 _ _ (fun j => (hv.h_a1 j).2),
        toZMod_hi32 _ _ (fun j => (hv.h_b1 j).2),
        hv.h_yHi.2, hlo,
        toZMod_hi32 _ _ (fun j => (hv.h_a2 j).2)] at h
      exact h
  have hStep3D : u64OfBytes d2 = Blake2b.rotR64 (u64OfBytes hv.d1 ^^^ u64OfBytes a2) 16 :=
    u64OfBytes_xor_rotR_byte hv.d1 a2 d2 2 (by decide) (by decide)
      (fun j => (hv.h_d1 j).1) (fun j => (hv.h_a2 j).1) (fun j => (hv.h_d2 j).1) hv.h_xor3
  -- Step 4: c2 = c1 + d2, b2 = rotr63(b1 ^ c2)
  have hStep4C : u64OfBytes c2 = u64OfBytes hv.c1 + u64OfBytes d2 := by
    refine add2_carry_sound hv.c1 d2 c2 cLo4 cHi4
      (fun j => (hv.h_c1 j).1) (fun j => (hv.h_d2 j).1) (fun j => (hv.h_c2 j).1)
      hcLo4_le hcHi4_le ?_ ?_
    · unfold computeGCarries at hcLo4_eq; dsimp only at hcLo4_eq
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        toZMod_lo32 _ _ (fun j => (hv.h_c1 j).2),
        toZMod_lo32 _ _ (fun j => (hv.h_d2 j).2),
        toZMod_lo32 _ _ (fun j => (hv.h_c2 j).2)] at hcLo4_eq
      exact hcLo4_eq
    · unfold computeGCarries at hcHi4_eq hcLo4_eq; dsimp only at hcHi4_eq hcLo4_eq
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        Goldilocks.toZMod_add,
        toZMod_hi32 _ _ (fun j => (hv.h_c1 j).2),
        toZMod_hi32 _ _ (fun j => (hv.h_d2 j).2), hcLo4_eq,
        toZMod_hi32 _ _ (fun j => (hv.h_c2 j).2)] at hcHi4_eq
      exact hcHi4_eq
  have hStep4B : u64OfBytes b2 = Blake2b.rotR64 (u64OfBytes hv.b1 ^^^ u64OfBytes c2) 63 := by
    refine rotr63_split7_sound hv.b1 c2 b2 t
      (fun j => (hv.h_b1 j).1) (fun j => (hv.h_c2 j).1) (fun j => (hv.h_b2 j).1) ht_le ?_
    intro j
    have h4 := hv.h_xor4 j
    rw [(hv.h_b2 j).2, ht_eq ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩, ht_eq j] at h4
    exact h4
  -- Combine all 4 steps to match `Blake2b.mix` identically!
  unfold Blake2b.mix
  dsimp only
  rw [← hStep1A, ← hStep1D, ← hStep2C, ← hStep2B, ← hStep3A, ← hStep3D, ← hStep4C, ← hStep4B]

/-! ## 5. Full 26-Half-Round Compression Refinement (`blake2b512Air_refines_compress`) -/

/-- Decoded 16-word `BLAKE2b` working vector `v[0..15]` at half-round `h`, accounting for the
even/odd lane rotation convention of `(π_a, π_b, π_c, π_d)`:
- On odd `h` (after `roundCol`): lane `L` holds `(v[L], v[4+L], v[8+L], v[12+L])`.
- On even `h` (after `B2Init` or `roundDiag`): lane `L` holds
  `(v[L], v[4 + (L+1)%4], v[8 + L^2], v[12 + (L+3)%4])`. -/
def stateOfHalfRound (h : Nat) (a2 b2 c2 d2 : Fin 4 → UInt64) : Blake2b.State :=
  if h % 2 = 1 then
    ⟨a2 0, a2 1, a2 2, a2 3,
     b2 0, b2 1, b2 2, b2 3,
     c2 0, c2 1, c2 2, c2 3,
     d2 0, d2 1, d2 2, d2 3⟩
  else
    ⟨a2 0, a2 1, a2 2, a2 3,
     b2 3, b2 0, b2 1, b2 2,
     c2 2, c2 3, c2 0, c2 1,
     d2 1, d2 2, d2 3, d2 0⟩

/-- Low 32 bits of a `UInt64` as `Nat < 2^32`. -/
def u64Lo32 (w : UInt64) : Nat := w.toNat % 2 ^ 32
/-- High 32 bits of a `UInt64` as `Nat < 2^32`. -/
def u64Hi32 (w : UInt64) : Nat := w.toNat / 2 ^ 32

theorem u64OfHalves_lo_hi (w : UInt64) : u64OfHalves (u64Lo32 w) (u64Hi32 w) = w := by
  apply UInt64.toNat_inj.mp
  unfold u64Lo32 u64Hi32
  have hlt := w.toNat_lt
  have hlo : w.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : w.toNat / 2 ^ 32 < 2 ^ 32 := by
    have : UInt64.size = 2 ^ 64 := rfl; omega
  rw [u64OfHalves_toNat _ _ hlo hhi]
  omega

/-- Extract word `idx : Fin 16` from `Blake2b.Block`. -/
def blockWord (m : Blake2b.Block) (idx : Fin 16) : UInt64 :=
  match idx.val with
  | 0 => m.m0  | 1 => m.m1  | 2 => m.m2  | 3 => m.m3
  | 4 => m.m4  | 5 => m.m5  | 6 => m.m6  | 7 => m.m7
  | 8 => m.m8  | 9 => m.m9  | 10 => m.m10 | 11 => m.m11
  | 12 => m.m12 | 13 => m.m13 | 14 => m.m14 | _ => m.m15

/-- Extract word `idx : Fin 8` from `Digest64`. -/
def digestWord (d : Digest64) (idx : Fin 8) : UInt64 :=
  match idx.val with
  | 0 => d.w0 | 1 => d.w1 | 2 => d.w2 | 3 => d.w3
  | 4 => d.w4 | 5 => d.w5 | 6 => d.w6 | _ => d.w7

private theorem fin4_xor2_lt (L : Fin 4) : L.val ^^^ 2 < 4 := by
  fin_cases L <;> decide

private theorem fin4_xor2_lt8 (L : Fin 4) : L.val ^^^ 2 < 8 :=
  lt_trans (fin4_xor2_lt L) (by decide)

private theorem mod4_xor2_lt8 (g : Nat) : (g % 4) ^^^ 2 < 8 :=
  fin4_xor2_lt8 ⟨g % 4, Nat.mod_lt _ (by decide)⟩

/-- Full 26-half-round witness bundle for one `BLAKE2b-512` compression at even `hInit`
(`h = hInit + 0 .. hInit + 25`, 4 lanes each = 104 macro-rows = 416 base rows).

**Explicit Proof Boundary:** This structure packages the extracted row-level bindings
(`h_init_*`, `h_col_step`, `h_diag_step`, `h_fin_carry`, `h_fin_xor`, `h_fin_out`) produced by
`LogUp-GKR` bus balance (`TAG_XOR`, `TAG_CARRY4`, `TAG_MSG_PAIR`, `TAG_B2_HCARRY`, `TAG_B2_OUT`)
and the shift-batching sumcheck (`shiftInAt`). Extracting this structure directly from a raw
verified `air_section` byte stream is an explicit proof boundary; conditioned on it,
`blake2b512Air_refines_compress` unconditionally proves exact RFC 7693 `BLAKE2b-512` equivalence. -/
structure ValidBlake2bCompression (trace : Nat → MacroRow Goldilocks) (hInit : Nat)
    (hIn : Digest64) (m : Blake2b.Block) (tLo : Nat) (isLast : Bool) (hOut : Digest64) : Type where
  hInit_even : hInit % 2 = 0
  tLo_lt     : tLo < 2 ^ 32
  -- Per-(half-round, lane) byte-word outputs `(a2, b2, c2, d2)` for `h_local = 0..24`
  a2Bytes    : Fin 25 → Fin 4 → Fin 8 → Nat
  b2Bytes    : Fin 25 → Fin 4 → Fin 8 → Nat
  c2Bytes    : Fin 25 → Fin 4 → Fin 8 → Nat
  d2Bytes    : Fin 25 → Fin 4 → Fin 8 → Nat
  h_a2_bind  : ∀ (k : Fin 25) (L : Fin 4),
    IsByteWord (gA2 (trace (macroIdx (hInit + k.val) L.val))) (a2Bytes k L)
  h_b2_bind  : ∀ (k : Fin 25) (L : Fin 4),
    IsByteWord (gB2 (trace (macroIdx (hInit + k.val) L.val))) (b2Bytes k L)
  h_c2_bind  : ∀ (k : Fin 25) (L : Fin 4),
    IsByteWord (gC2 (trace (macroIdx (hInit + k.val) L.val))) (c2Bytes k L)
  h_d2_bind  : ∀ (k : Fin 25) (L : Fin 4),
    IsByteWord (gD2 (trace (macroIdx (hInit + k.val) L.val))) (d2Bytes k L)
  -- `h_local = 0` (`B2Init`): `a2 = hIn[L]`, `b2 = hIn[4+(L+1)%4]`, `c2 = IV[L^2]`, `d2 = v_init[12+(L+3)%4]`
  h_init_a2  : ∀ L : Fin 4, u64OfBytes (a2Bytes 0 L) = digestWord hIn ⟨L.val, by omega⟩
  h_init_b2  : ∀ L : Fin 4, u64OfBytes (b2Bytes 0 L) = digestWord hIn ⟨4 + (L.val + 1) % 4, by omega⟩
  h_init_c2  : ∀ L : Fin 4, u64OfBytes (c2Bytes 0 L) = ivWord ⟨L.val ^^^ 2, fin4_xor2_lt8 L⟩
  h_init_d2_0 : u64OfBytes (d2Bytes 0 0) = iv.w7
  h_init_d2_1 : u64OfBytes (d2Bytes 0 1) = iv.w4 ^^^ tLo.toUInt64
  h_init_d2_2 : u64OfBytes (d2Bytes 0 2) = iv.w5
  h_init_d2_3 : u64OfBytes (d2Bytes 0 3) = iv.w6 ^^^ (if isLast then 0xffffffffffffffff else 0)
  -- `h_local = 1..24`: all 24 half-rounds (`12` rounds × Col/Diag) satisfy `ValidGCallRow`
  -- with predecessor routing `shiftInAt trace (hInit + k) L` and `sigmaBlock r m` message words!
  h_col_step : ∀ (r : Fin 12) (L : Fin 4),
    let h := hInit + (2 * r.val + 1)
    let kPrev : Fin 25 := ⟨2 * r.val, by omega⟩
    let kCur : Fin 25 := ⟨2 * r.val + 1, by omega⟩
    let pm := sigmaBlock r.val m
    let xw := blockWord pm ⟨2 * L.val, by omega⟩
    let yw := blockWord pm ⟨2 * L.val + 1, by omega⟩
    ValidGCallRow (trace (macroIdx h L.val)) (shiftInAt trace h L.val)
      (a2Bytes kPrev L)
      (b2Bytes kPrev ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
      (c2Bytes kPrev ⟨L.val ^^^ 2, fin4_xor2_lt L⟩)
      (d2Bytes kPrev ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
      (a2Bytes kCur L) (b2Bytes kCur L) (c2Bytes kCur L) (d2Bytes kCur L)
      (u64Lo32 xw) (u64Hi32 xw) (u64Lo32 yw) (u64Hi32 yw)
  h_diag_step : ∀ (r : Fin 12) (L : Fin 4),
    let h := hInit + (2 * r.val + 2)
    let kPrev : Fin 25 := ⟨2 * r.val + 1, by omega⟩
    let kCur : Fin 25 := ⟨2 * r.val + 2, by omega⟩
    let pm := sigmaBlock r.val m
    let xw := blockWord pm ⟨8 + 2 * L.val, by omega⟩
    let yw := blockWord pm ⟨8 + 2 * L.val + 1, by omega⟩
    ValidGCallRow (trace (macroIdx h L.val)) (shiftInAt trace h L.val)
      (a2Bytes kPrev L)
      (b2Bytes kPrev ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
      (c2Bytes kPrev ⟨L.val ^^^ 2, fin4_xor2_lt L⟩)
      (d2Bytes kPrev ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
      (a2Bytes kCur L) (b2Bytes kCur L) (c2Bytes kCur L) (d2Bytes kCur L)
      (u64Lo32 xw) (u64Hi32 xw) (u64Lo32 yw) (u64Hi32 yw)
  -- `h_local = 25` (`B2Fin`): reads `(v_end[L], v_end[4+L], v_end[8+L], v_end[12+L])` via `π_*`
  -- and checks the 32 `TAG_XOR` lookups for `hOut = hIn ^ v_end_lo ^ v_end_hi`!
  t0Bytes    : Fin 4 → Fin 8 → Nat
  t1Bytes    : Fin 4 → Fin 8 → Nat
  hInLoBytes : Fin 4 → Fin 8 → Nat
  hInHiBytes : Fin 4 → Fin 8 → Nat
  hOutLoBytes : Fin 4 → Fin 8 → Nat
  hOutHiBytes : Fin 4 → Fin 8 → Nat
  h_fin_bytes : ∀ L : Fin 4,
    (∀ j, t0Bytes L j < 256) ∧ (∀ j, t1Bytes L j < 256) ∧
    (∀ j, hInLoBytes L j < 256) ∧ (∀ j, hInHiBytes L j < 256) ∧
    (∀ j, hOutLoBytes L j < 256) ∧ (∀ j, hOutHiBytes L j < 256)
  h_fin_carry : ∀ L : Fin 4,
    u64OfBytes (hInLoBytes L) = digestWord hIn ⟨L.val, by omega⟩ ∧
    u64OfBytes (hInHiBytes L) = digestWord hIn ⟨4 + L.val, by omega⟩
  h_fin_xor : ∀ (L : Fin 4) (j : Fin 8),
    t0Bytes L j = a2Bytes ⟨24, by decide⟩ L j ^^^ c2Bytes ⟨24, by decide⟩ ⟨L.val ^^^ 2, fin4_xor2_lt L⟩ j ∧
    t1Bytes L j = b2Bytes ⟨24, by decide⟩ ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ j ^^^
                  d2Bytes ⟨24, by decide⟩ ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ j ∧
    hOutLoBytes L j = hInLoBytes L j ^^^ t0Bytes L j ∧
    hOutHiBytes L j = hInHiBytes L j ^^^ t1Bytes L j
  h_fin_out : ∀ L : Fin 4,
    u64OfBytes (hOutLoBytes L) = digestWord hOut ⟨L.val, by omega⟩ ∧
    u64OfBytes (hOutHiBytes L) = digestWord hOut ⟨4 + L.val, by omega⟩

/-- Helper lemma: `B2Init` constraints (`b2BoundaryResiduals` + `4` `TAG_XOR` checks for `IV4 ^ tLo`)
imply the exact `h_init_c2` and `h_init_d2_*` identities for `initCompressState`! -/
theorem b2Init_boundary_implies_iv (g : Nat) (xHi : Array Goldilocks) (w : MacroRow Goldilocks)
    (tLoBytes : Fin 4 → Nat) (f0Nat : Nat) (c2 d2 : Fin 8 → Nat)
    (hL_bit0 : Goldilocks.toZMod (xHi.getD 0 0) = ((g % 2 : Nat) : GoldilocksField))
    (hL_bit1 : Goldilocks.toZMod (xHi.getD 1 0) = (((g / 2) % 2 : Nat) : GoldilocksField))
    (hsBI : selBInit w = 1)
    (hres : ∀ r ∈ b2BoundaryResiduals xHi w, r = Goldilocks.zero)
    (hc2 : IsByteWord (gC2 w) c2) (hd2 : IsByteWord (gD2 w) d2)
    (htLo : ∀ k : Fin 4, tLoBytes k < 256)
    (hf0 : f0Nat ≤ 1 ∧ Goldilocks.toZMod (b2InitF0 w) = (f0Nat : GoldilocksField))
    (hxorIv4 : g % 4 = 1 → ∀ k : Fin 4, d2 ⟨k.val, by omega⟩ = ivByteNat 4 ⟨k.val, by omega⟩ ^^^ tLoBytes k) :
    let L : Fin 4 := ⟨g % 4, Nat.mod_lt _ (by decide)⟩
    let tLo : Nat := tLoBytes 0 + 256 * tLoBytes 1 + 65536 * tLoBytes 2 + 16777216 * tLoBytes 3
    u64OfBytes c2 = ivWord ⟨L.val ^^^ 2, fin4_xor2_lt8 L⟩ ∧
    (L.val = 0 → u64OfBytes d2 = iv.w7) ∧
    (L.val = 1 → u64OfBytes d2 = iv.w4 ^^^ tLo.toUInt64) ∧
    (L.val = 2 → u64OfBytes d2 = iv.w5) ∧
    (L.val = 3 → u64OfBytes d2 = iv.w6 ^^^ (if f0Nat = 1 then 0xffffffffffffffff else 0)) := by
  have heqLane : ∀ i : Fin 4,
      Goldilocks.toZMod (eqLane i (xHi.getD 0 0) (xHi.getD 1 0)) =
        if i.val = g % 4 then 1 else 0 := fun i => by
    unfold eqLane
    have hb0 : g % 2 = (g % 4) % 2 := by omega
    have hb1 : (g / 2) % 2 = (g % 4) / 2 := by omega
    have hm : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
    fin_cases i <;> rcases hm with h | h | h | h <;>
      simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
        Goldilocks.toZMod_one, hL_bit0, hL_bit1, hb0, hb1, h, Nat.cast_zero, Nat.cast_one,
        sub_zero, sub_self, mul_zero, mul_one, Nat.reduceEqDiff]
  have hbyteEq : ∀ (x y : Nat), x < 256 → y < 256 →
      (x : GoldilocksField) = (y : GoldilocksField) → x = y := fun x y hx hy hxy => by
    have hp : 256 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hv := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hiv_word : ∀ i : Fin 8, u64OfBytes (fun j => ivByteNat i j) = ivWord i := fun i => by
    have hEq : (fun j => ivByteNat i j) = byteOfU64 (ivWord i) := rfl
    rw [hEq]
    exact u64OfBytes_byteOfU64 (ivWord i)
  have hiv_lt : ∀ i j : Fin 8, ivByteNat i j < 256 := fun i j => byteOfU64_lt (ivWord i) j
  -- Unpack `b2BoundaryResiduals` blocks
  have hmem : ∀ {xs ys : List Goldilocks}, (∀ r ∈ xs ++ ys, r = Goldilocks.zero) →
      (∀ r ∈ xs, r = Goldilocks.zero) ∧ (∀ r ∈ ys, r = Goldilocks.zero) := fun hxy =>
    ⟨fun r hr => hxy r (List.mem_append_left _ hr),
     fun r hr => hxy r (List.mem_append_right _ hr)⟩
  unfold b2BoundaryResiduals at hres; dsimp only at hres
  obtain ⟨hp1, hd2Iv⟩ := hmem hres
  obtain ⟨_, hc2Iv⟩ := hmem hp1
  have hd2L0 : ∀ j : Fin 8,
      selBInit w * eqLane ⟨0, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
        (gD2 w j - fieldOfNat (ivByteNat 7 j)) = Goldilocks.zero := fun j =>
    hd2Iv _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by by_cases hj : j.val ≥ 4 <;> simp [hj]⟩)
  have hd2L1Hi : ∀ (j : Fin 8), j.val ≥ 4 →
      selBInit w * eqLane ⟨1, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
        (gD2 w j - fieldOfNat (ivByteNat 4 j)) = Goldilocks.zero := fun j hj =>
    hd2Iv _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [hj]⟩)
  have hd2L2 : ∀ j : Fin 8,
      selBInit w * eqLane ⟨2, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
        (gD2 w j - fieldOfNat (ivByteNat 5 j)) = Goldilocks.zero := fun j =>
    hd2Iv _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by by_cases hj : j.val ≥ 4 <;> simp [hj]⟩)
  have hd2L3 : ∀ j : Fin 8,
      selBInit w * eqLane ⟨3, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
        (gD2 w j - (((1 : Goldilocks) - b2InitF0 w) * fieldOfNat (ivByteNat 6 j) +
          b2InitF0 w * fieldOfNat (255 - ivByteNat 6 j))) = Goldilocks.zero := fun j =>
    hd2Iv _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by by_cases hj : j.val ≥ 4 <;> simp [hj]⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `c2 = IV[L ^ 2]`
    have hcb : ∀ j : Fin 8, c2 j = ivByteNat ⟨(g % 4) ^^^ 2, mod4_xor2_lt8 g⟩ j := fun j => by
      have hj := hc2Iv _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      have hz := congrArg Goldilocks.toZMod hj
      simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
        toZMod_fieldOfNat, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsBI, one_mul,
        heqLane, (hc2 j).2] at hz
      have hm : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · simp only [h, Nat.reduceEqDiff, ↓reduceIte, one_mul, zero_mul, add_zero] at hz ⊢
        exact hbyteEq _ _ (hc2 j).1 (hiv_lt _ j) (sub_eq_zero.mp hz)
      · simp only [h, Nat.reduceEqDiff, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add] at hz ⊢
        exact hbyteEq _ _ (hc2 j).1 (hiv_lt _ j) (sub_eq_zero.mp hz)
      · simp only [h, Nat.reduceEqDiff, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add] at hz ⊢
        exact hbyteEq _ _ (hc2 j).1 (hiv_lt _ j) (sub_eq_zero.mp hz)
      · simp only [h, Nat.reduceEqDiff, ↓reduceIte, one_mul, zero_mul, zero_add] at hz ⊢
        exact hbyteEq _ _ (hc2 j).1 (hiv_lt _ j) (sub_eq_zero.mp hz)
    have hfun : c2 = fun j => ivByteNat ⟨(g % 4) ^^^ 2, mod4_xor2_lt8 g⟩ j := funext hcb
    rw [hfun]
    exact hiv_word ⟨(g % 4) ^^^ 2, mod4_xor2_lt8 g⟩
  · -- `L = 0`: `d2 = iv.w7`
    intro h0
    dsimp only at h0
    have hdb : ∀ j : Fin 8, d2 j = ivByteNat 7 j := fun j => by
      have hj := hd2L0 j
      have hz := congrArg Goldilocks.toZMod hj
      simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_fieldOfNat,
        gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsBI, one_mul, heqLane, h0,
        ↓reduceIte, (hd2 j).2] at hz
      exact hbyteEq _ _ (hd2 j).1 (hiv_lt 7 j) (sub_eq_zero.mp hz)
    have hfun : d2 = fun j => ivByteNat 7 j := funext hdb
    rw [hfun]
    exact hiv_word 7
  · -- `L = 1`: `d2 = iv.w4 ^^^ tLo.toUInt64`
    intro h1
    dsimp only at h1
    let tLoArr : Fin 8 → Nat := fun j => if h : j.val < 4 then tLoBytes ⟨j.val, h⟩ else 0
    have htLoArr_lt : ∀ j, tLoArr j < 256 := fun j => by
      dsimp [tLoArr]; split_ifs with h
      · exact htLo ⟨j.val, h⟩
      · decide
    have htLo_u64 : u64OfBytes tLoArr =
        (tLoBytes 0 + 256 * tLoBytes 1 + 65536 * tLoBytes 2 + 16777216 * tLoBytes 3).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [u64OfBytes_toNat tLoArr htLoArr_lt]
      unfold wordNat lo32Nat hi32Nat
      dsimp only [tLoArr]
      have h0 := htLo 0; have h1' := htLo 1; have h2 := htLo 2; have h3 := htLo 3
      show tLoBytes 0 + 256 * tLoBytes 1 + 65536 * tLoBytes 2 + 16777216 * tLoBytes 3 + 2 ^ 32 * 0 =
        (tLoBytes 0 + 256 * tLoBytes 1 + 65536 * tLoBytes 2 + 16777216 * tLoBytes 3) % 2 ^ 64
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    change u64OfBytes d2 = ivWord 4 ^^^ _
    rw [← hiv_word 4, ← htLo_u64]
    refine u64OfBytes_xor (fun j => ivByteNat 4 j) tLoArr d2 (hiv_lt 4) htLoArr_lt
      (fun j => (hd2 j).1) ?_
    intro j
    by_cases hj4 : j.val < 4
    · dsimp only [tLoArr]; simp only [hj4, ↓reduceDIte]
      exact hxorIv4 h1 ⟨j.val, hj4⟩
    · dsimp only [tLoArr]; simp only [hj4, ↓reduceDIte, Nat.xor_zero]
      have hj := hd2L1Hi j (by omega)
      have hz := congrArg Goldilocks.toZMod hj
      simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_fieldOfNat,
        gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsBI, one_mul, heqLane, h1,
        ↓reduceIte, (hd2 j).2] at hz
      exact hbyteEq _ _ (hd2 j).1 (hiv_lt 4 j) (sub_eq_zero.mp hz)
  · -- `L = 2`: `d2 = iv.w5`
    intro h2
    dsimp only at h2
    have hdb : ∀ j : Fin 8, d2 j = ivByteNat 5 j := fun j => by
      have hj := hd2L2 j
      have hz := congrArg Goldilocks.toZMod hj
      simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, toZMod_fieldOfNat,
        gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsBI, one_mul, heqLane, h2,
        ↓reduceIte, (hd2 j).2] at hz
      exact hbyteEq _ _ (hd2 j).1 (hiv_lt 5 j) (sub_eq_zero.mp hz)
    have hfun : d2 = fun j => ivByteNat 5 j := funext hdb
    rw [hfun]
    exact hiv_word 5
  · -- `L = 3`: `d2 = iv.w6 ^^^ f0_mask`
    intro h3
    dsimp only at h3
    let fMaskBytes : Fin 8 → Nat := fun _ => if f0Nat = 1 then 255 else 0
    have hfMask_lt : ∀ j, fMaskBytes j < 256 := fun _ => by dsimp [fMaskBytes]; split_ifs <;> decide
    have hfMask_u64 : u64OfBytes fMaskBytes = if f0Nat = 1 then 0xffffffffffffffff else 0 := by
      have h01 := hf0.1
      dsimp only [fMaskBytes]
      interval_cases f0Nat <;> decide
    change u64OfBytes d2 = ivWord 6 ^^^ _
    rw [← hiv_word 6, ← hfMask_u64]
    refine u64OfBytes_xor (fun j => ivByteNat 6 j) fMaskBytes d2 (hiv_lt 6) hfMask_lt
      (fun j => (hd2 j).1) ?_
    intro j
    have hj := hd2L3 j
    have hz := congrArg Goldilocks.toZMod hj
    simp only [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_add,
      Goldilocks.toZMod_one, toZMod_fieldOfNat, gl_toZMod_zero,
      (toZMod_eq_one_iff _).mpr hsBI, one_mul, heqLane, h3, ite_true, (hd2 j).2, hf0.2] at hz
    have h01 := hf0.1
    dsimp only [fMaskBytes]
    interval_cases f0Nat
    · simp only [Nat.zero_ne_one, ↓reduceIte, Nat.xor_zero]
      rw [Nat.cast_zero, sub_zero, one_mul, zero_mul, add_zero] at hz
      exact hbyteEq _ _ (hd2 j).1 (hiv_lt 6 j) (sub_eq_zero.mp hz)
    · simp only [↓reduceIte]
      rw [Nat.cast_one, sub_self, zero_mul, one_mul, zero_add] at hz
      have hd_sub := hbyteEq _ _ (hd2 j).1 (by have := hiv_lt 6 j; omega) (sub_eq_zero.mp hz)
      rw [hd_sub]
      fin_cases j <;> decide

/-- **End-to-End 26-Half-Round RFC 7693 `BLAKE2b-512` Compression Refinement Theorem:**
Whenever a 26-half-round `Blake2b512Chip` block (`416` base rows) satisfies the AIR constraints
and `ByteXorLut` / `Carry4Lut` / `TAG_MSG_PAIR` / `TAG_B2_HCARRY` bus memberships, its `TAG_B2_OUT`
output equals `Cryptix.CertiFRI.P3.Blake2b.compress hIn m tLo.toUInt64 0 isLast` EXACTLY! -/
theorem blake2b512Air_refines_compress {trace : Nat → MacroRow Goldilocks} {hInit : Nat}
    {hIn : Digest64} {m : Blake2b.Block} {tLo : Nat} {isLast : Bool} {hOut : Digest64}
    (hv : ValidBlake2bCompression trace hInit hIn m tLo isLast hOut) :
    hOut = Cryptix.CertiFRI.P3.Blake2b.compress hIn m tLo.toUInt64 0 isLast := by
  let st (k : Fin 25) : Blake2b.State :=
    stateOfHalfRound (hInit + k.val)
      (fun L => u64OfBytes (hv.a2Bytes k L))
      (fun L => u64OfBytes (hv.b2Bytes k L))
      (fun L => u64OfBytes (hv.c2Bytes k L))
      (fun L => u64OfBytes (hv.d2Bytes k L))
  -- 1. `k = 0` (`B2Init`) equals `initCompressState hIn tLo.toUInt64 0 isLast`
  have hInitSt : st 0 = Blake2b.initCompressState hIn tLo.toUInt64 0 isLast := by
    have heven : (hInit + 0) % 2 ≠ 1 := by have := hv.hInit_even; omega
    simp only [st, stateOfHalfRound, Fin.val_zero, heven, ↓reduceIte, Blake2b.initCompressState]
    have ha0 := hv.h_init_a2 0; have ha1 := hv.h_init_a2 1
    have ha2 := hv.h_init_a2 2; have ha3 := hv.h_init_a2 3
    have hb0 := hv.h_init_b2 0; have hb1 := hv.h_init_b2 1
    have hb2 := hv.h_init_b2 2; have hb3 := hv.h_init_b2 3
    have hc0 := hv.h_init_c2 0; have hc1 := hv.h_init_c2 1
    have hc2 := hv.h_init_c2 2; have hc3 := hv.h_init_c2 3
    simp only [digestWord, ivWord, Fin.val_zero, Fin.val_one] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3
    rw [ha0, ha1, ha2, ha3, hb3, hb0, hb1, hb2, hc2, hc3, hc0, hc1,
      hv.h_init_d2_1, hv.h_init_d2_2, hv.h_init_d2_3, hv.h_init_d2_0]
    simp
  -- 2. For each round `r : Fin 12`, `st (2*r + 1) = roundCol (st (2*r)) (sigmaBlock r m)`
  have hCol : ∀ r : Fin 12,
      st ⟨2 * r.val + 1, by omega⟩ =
        Blake2b.roundCol (st ⟨2 * r.val, by omega⟩) (sigmaBlock r.val m) := fun r => by
    have heven : (hInit + 2 * r.val) % 2 ≠ 1 := by have := hv.hInit_even; omega
    have hodd : (hInit + (2 * r.val + 1)) % 2 = 1 := by have := hv.hInit_even; omega
    have hm0 := gCall_refines_mix (hv.h_col_step r 0)
    have hm1 := gCall_refines_mix (hv.h_col_step r 1)
    have hm2 := gCall_refines_mix (hv.h_col_step r 2)
    have hm3 := gCall_refines_mix (hv.h_col_step r 3)
    simp only [u64OfHalves_lo_hi] at hm0 hm1 hm2 hm3
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val, _⟩ 0))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val, _⟩ 3)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val, _⟩ 2))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val, _⟩ 1)) (sigmaBlock r.val m).m0 (sigmaBlock r.val m).m1 at hm0
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val, _⟩ 1))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val, _⟩ 0)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val, _⟩ 3))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val, _⟩ 2)) (sigmaBlock r.val m).m2 (sigmaBlock r.val m).m3 at hm1
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val, _⟩ 2))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val, _⟩ 1)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val, _⟩ 0))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val, _⟩ 3)) (sigmaBlock r.val m).m4 (sigmaBlock r.val m).m5 at hm2
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val, _⟩ 3))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val, _⟩ 2)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val, _⟩ 1))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val, _⟩ 0)) (sigmaBlock r.val m).m6 (sigmaBlock r.val m).m7 at hm3
    simp only [st, stateOfHalfRound, heven, hodd, ↓reduceIte, Blake2b.roundCol]
    rw [← hm0, ← hm1, ← hm2, ← hm3]
  -- 3. For each round `r : Fin 12`, `st (2*r + 2) = roundDiag (st (2*r + 1)) (sigmaBlock r m)`
  have hDiag : ∀ r : Fin 12,
      st ⟨2 * r.val + 2, by omega⟩ =
        Blake2b.roundDiag (st ⟨2 * r.val + 1, by omega⟩) (sigmaBlock r.val m) := fun r => by
    have hodd : (hInit + (2 * r.val + 1)) % 2 = 1 := by have := hv.hInit_even; omega
    have heven : (hInit + (2 * r.val + 2)) % 2 ≠ 1 := by have := hv.hInit_even; omega
    have hm0 := gCall_refines_mix (hv.h_diag_step r 0)
    have hm1 := gCall_refines_mix (hv.h_diag_step r 1)
    have hm2 := gCall_refines_mix (hv.h_diag_step r 2)
    have hm3 := gCall_refines_mix (hv.h_diag_step r 3)
    simp only [u64OfHalves_lo_hi] at hm0 hm1 hm2 hm3
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val + 1, _⟩ 0))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val + 1, _⟩ 1)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val + 1, _⟩ 2))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val + 1, _⟩ 3)) (sigmaBlock r.val m).m8 (sigmaBlock r.val m).m9 at hm0
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val + 1, _⟩ 1))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val + 1, _⟩ 2)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val + 1, _⟩ 3))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val + 1, _⟩ 0)) (sigmaBlock r.val m).m10 (sigmaBlock r.val m).m11 at hm1
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val + 1, _⟩ 2))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val + 1, _⟩ 3)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val + 1, _⟩ 0))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val + 1, _⟩ 1)) (sigmaBlock r.val m).m12 (sigmaBlock r.val m).m13 at hm2
    change (_, _, _, _) = Blake2b.mix (u64OfBytes (hv.a2Bytes ⟨2 * r.val + 1, _⟩ 3))
      (u64OfBytes (hv.b2Bytes ⟨2 * r.val + 1, _⟩ 0)) (u64OfBytes (hv.c2Bytes ⟨2 * r.val + 1, _⟩ 1))
      (u64OfBytes (hv.d2Bytes ⟨2 * r.val + 1, _⟩ 2)) (sigmaBlock r.val m).m14 (sigmaBlock r.val m).m15 at hm3
    simp only [st, stateOfHalfRound, heven, hodd, ↓reduceIte, Blake2b.roundDiag]
    rw [← hm0, ← hm1, ← hm2, ← hm3]
  -- 4. Induction over all 12 rounds: `st 24 = rounds12 (st 0) m`
  have hRounds : ∀ (k : Nat) (hk : k ≤ 12),
      st ⟨2 * k, by omega⟩ = Blake2b.roundsFrom 0 k (st 0) m := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hstep : Blake2b.roundsFrom 0 (k + 1) (st 0) m =
          Blake2b.round k (Blake2b.roundsFrom 0 k (st 0) m) m := by
        have hgen : ∀ (r n : Nat) (s : Blake2b.State),
            Blake2b.roundsFrom r (n + 1) s m =
              Blake2b.round (r + n) (Blake2b.roundsFrom r n s m) m := by
          intro r n
          induction n generalizing r with
          | zero => intro s; simp [Blake2b.roundsFrom]
          | succ n ihn =>
            intro s
            rw [Blake2b.roundsFrom, ihn (r + 1) (Blake2b.round r s m), Blake2b.roundsFrom]
            congr 1; omega
        simpa using hgen 0 k (st 0)
      rw [hstep, ← ih (by omega)]
      dsimp only [Blake2b.round]
      have hk2 : (⟨2 * (k + 1), by omega⟩ : Fin 25) = ⟨2 * k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk2]
      have hc := hCol ⟨k, by omega⟩
      have hd := hDiag ⟨k, by omega⟩
      dsimp only at hc hd
      rw [← hc, ← hd]
  have hEnd : st ⟨24, by decide⟩ = Blake2b.rounds12 (Blake2b.initCompressState hIn tLo.toUInt64 0 isLast) m := by
    rw [← hInitSt]
    exact hRounds 12 le_rfl
  -- 5. `B2Fin` (`h_local = 25`) equals `finalizeCompress hIn (st 24)`
  have hFinLane : ∀ L : Fin 4,
      digestWord hOut ⟨L.val, by omega⟩ =
        digestWord hIn ⟨L.val, by omega⟩ ^^^
          (u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ L) ^^^
           u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ ⟨L.val ^^^ 2, fin4_xor2_lt L⟩)) ∧
      digestWord hOut ⟨4 + L.val, by omega⟩ =
        digestWord hIn ⟨4 + L.val, by omega⟩ ^^^
          (u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩) ^^^
           u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)) := by
    intro L
    have hbL := hv.h_fin_bytes L
    have hcL := hv.h_fin_carry L
    have hoL := hv.h_fin_out L
    have ht0 : u64OfBytes (hv.t0Bytes L) =
        u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ L) ^^^
        u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ ⟨L.val ^^^ 2, fin4_xor2_lt L⟩) :=
      u64OfBytes_xor _ _ _ (fun j => (hv.h_a2_bind ⟨24, by decide⟩ L j).1)
        (fun j => (hv.h_c2_bind ⟨24, by decide⟩ ⟨L.val ^^^ 2, fin4_xor2_lt L⟩ j).1) hbL.1
        (fun j => (hv.h_fin_xor L j).1)
    have ht1 : u64OfBytes (hv.t1Bytes L) =
        u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩) ^^^
        u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) :=
      u64OfBytes_xor _ _ _
        (fun j => (hv.h_b2_bind ⟨24, by decide⟩ ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩ j).1)
        (fun j => (hv.h_d2_bind ⟨24, by decide⟩ ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ j).1)
        hbL.2.1 (fun j => (hv.h_fin_xor L j).2.1)
    have ho0 : u64OfBytes (hv.hOutLoBytes L) = u64OfBytes (hv.hInLoBytes L) ^^^ u64OfBytes (hv.t0Bytes L) :=
      u64OfBytes_xor _ _ _ hbL.2.2.1 hbL.1 hbL.2.2.2.2.1 (fun j => (hv.h_fin_xor L j).2.2.1)
    have ho1 : u64OfBytes (hv.hOutHiBytes L) = u64OfBytes (hv.hInHiBytes L) ^^^ u64OfBytes (hv.t1Bytes L) :=
      u64OfBytes_xor _ _ _ hbL.2.2.2.1 hbL.2.1 hbL.2.2.2.2.2 (fun j => (hv.h_fin_xor L j).2.2.2)
    rw [← hoL.1, ← hoL.2, ho0, ho1, hcL.1, hcL.2, ht0, ht1]
    exact ⟨rfl, rfl⟩
  unfold Blake2b.compress
  rw [← hEnd]
  have heven24 : (hInit + 24) % 2 ≠ 1 := by have := hv.hInit_even; omega
  have hL0 := hFinLane 0; have hL1 := hFinLane 1; have hL2 := hFinLane 2; have hL3 := hFinLane 3
  change hOut.w0 = hIn.w0 ^^^ (u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 0) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 2)) ∧
         hOut.w4 = hIn.w4 ^^^ (u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 3) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 1)) at hL0
  change hOut.w1 = hIn.w1 ^^^ (u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 1) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 3)) ∧
         hOut.w5 = hIn.w5 ^^^ (u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 0) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 2)) at hL1
  change hOut.w2 = hIn.w2 ^^^ (u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 2) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 0)) ∧
         hOut.w6 = hIn.w6 ^^^ (u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 1) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 3)) at hL2
  change hOut.w3 = hIn.w3 ^^^ (u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 3) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 1)) ∧
         hOut.w7 = hIn.w7 ^^^ (u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 2) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 0)) at hL3
  unfold Blake2b.finalizeCompress
  simp only [st, stateOfHalfRound, heven24, ↓reduceIte]
  have hw0 : hOut.w0 = hIn.w0 ^^^ u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 0) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 2) := by
    rw [hL0.1, UInt64.xor_assoc]
  have hw1 : hOut.w1 = hIn.w1 ^^^ u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 1) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 3) := by
    rw [hL1.1, UInt64.xor_assoc]
  have hw2 : hOut.w2 = hIn.w2 ^^^ u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 2) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 0) := by
    rw [hL2.1, UInt64.xor_assoc]
  have hw3 : hOut.w3 = hIn.w3 ^^^ u64OfBytes (hv.a2Bytes ⟨24, by decide⟩ 3) ^^^ u64OfBytes (hv.c2Bytes ⟨24, by decide⟩ 1) := by
    rw [hL3.1, UInt64.xor_assoc]
  have hw4 : hOut.w4 = hIn.w4 ^^^ u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 3) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 1) := by
    rw [hL0.2, UInt64.xor_assoc]
  have hw5 : hOut.w5 = hIn.w5 ^^^ u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 0) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 2) := by
    rw [hL1.2, UInt64.xor_assoc]
  have hw6 : hOut.w6 = hIn.w6 ^^^ u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 1) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 3) := by
    rw [hL2.2, UInt64.xor_assoc]
  have hw7 : hOut.w7 = hIn.w7 ^^^ u64OfBytes (hv.b2Bytes ⟨24, by decide⟩ 2) ^^^ u64OfBytes (hv.d2Bytes ⟨24, by decide⟩ 0) := by
    rw [hL3.2, UInt64.xor_assoc]
  have hmk : ∀ (a b : Digest64), a.w0 = b.w0 → a.w1 = b.w1 → a.w2 = b.w2 → a.w3 = b.w3 →
      a.w4 = b.w4 → a.w5 = b.w5 → a.w6 = b.w6 → a.w7 = b.w7 → a = b := by
    intro a b h0 h1 h2 h3 h4 h5 h6 h7; cases a; cases b; congr
  exact hmk hOut _ hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7

/-- Direct transfer to `Cryptix.CertiBlake2b.compress` via `Cryptix.CertiBlake2b.P3Bridge`. -/
theorem blake2b512Air_refines_certiBlake2b {trace : Nat → MacroRow Goldilocks} {hInit : Nat}
    {hIn : Digest64} {m : Blake2b.Block} {tLo : Nat} {isLast : Bool} {hOut : Digest64}
    (hv : ValidBlake2bCompression trace hInit hIn m tLo isLast hOut) :
    Cryptix.CertiBlake2b.P3Bridge.ofP3Digest hOut =
      Cryptix.CertiBlake2b.compress
        (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest hIn)
        (Cryptix.CertiBlake2b.P3Bridge.ofP3Block m) tLo.toUInt64 0 isLast := by
  rw [blake2b512Air_refines_compress hv]
  have hc := Cryptix.CertiBlake2b.P3Bridge.compress_eq
    (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest hIn)
    (Cryptix.CertiBlake2b.P3Bridge.ofP3Block m) tLo.toUInt64 0 isLast
  rw [Cryptix.CertiBlake2b.P3Bridge.toP3Digest_ofP3Digest,
      Cryptix.CertiBlake2b.P3Bridge.toP3Block_ofP3Block] at hc
  rw [← hc, Cryptix.CertiBlake2b.P3Bridge.ofP3Digest_toP3Digest]

/-! ## 5b. Helium QC P0-1 Predecessor-Row-Type & Unbroken 26-Step Chain Soundness (`#1302`/`#1303`) -/

/-- For EVERY half-round `h` and EVERY lane `L : Fin 4`, the 4 predecessors
`{piA h L, piB h L, piC h L, piD h L}` surject onto ALL 4 lanes `Fin 4` of half-round `h - 1`. -/
private theorem pred_lanes_cover_fin4 (h : Nat) (L L' : Fin 4) :
    (h - 1, L'.val) = piA h L.val ∨
    (h - 1, L'.val) = piB h L.val ∨
    (h - 1, L'.val) = piC h L.val ∨
    (h - 1, L'.val) = piD h L.val := by
  unfold piA piB piC piD
  rcases Nat.mod_two_eq_zero_or_one h with he | ho
  · simp only [he, beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    fin_cases L <;> fin_cases L' <;> decide
  · have hne : (h % 2 == 0) = false := by rw [ho]; decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    fin_cases L <;> fin_cases L' <;> decide

/-- **P0-1 `s_G` Predecessor Soundness (`w_shift[32..40]`):**
If `(h, L)` executes `s_G = 1` and `gCallResiduals` vanish with `shiftInAt trace h L`, then:
1. `1 ≤ h` (`h = 0` wrap-around is impossible since `shiftInAt trace 0 L` is all zero!), AND
2. ALL 4 lanes of half-round `h - 1` have `selG = 1 ∨ selBInit = 1`! -/
theorem gCall_pred_sound (trace : Nat → MacroRow Goldilocks) (h : Nat) (L : Fin 4)
    (hsG : selG (trace (macroIdx h L.val)) = 1)
    (hRes : ∀ r ∈ gCallResiduals inv2_32Base (trace (macroIdx h L.val)) (shiftInAt trace h L.val),
      r = Goldilocks.zero)
    (hPart : ∀ g,
      (selG (trace g) = 0 ∨ selG (trace g) = 1) ∧
      (selBInit (trace g) = 0 ∨ selBInit (trace g) = 1)) :
    1 ≤ h ∧ ∀ L' : Fin 4,
      selG (trace (macroIdx (h - 1) L'.val)) = 1 ∨
      selBInit (trace (macroIdx (h - 1) L'.val)) = 1 := by
  have hpred : ∀ r : Fin 4,
      Goldilocks.toZMod ((shiftInAt trace h L.val).sGPrev r) +
      Goldilocks.toZMod ((shiftInAt trace h L.val).sBInitPrev r) = 1 := fun r => by
    have hr := hRes _ (by
      unfold gCallResiduals
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)))))
    have hz := congrArg Goldilocks.toZMod hr
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_sub,
      Goldilocks.toZMod_one, gl_toZMod_zero, (toZMod_eq_one_iff _).mpr hsG, one_mul] at hz
    linear_combination -hz
  have hh_pos : 1 ≤ h := by
    by_contra hlt
    have h0 : h = 0 := by omega
    subst h0
    have hp0 := hpred 0
    simp only [shiftInAt, beq_self_eq_true, ↓reduceIte, Goldilocks.toZMod_zero, add_zero] at hp0
    exact zero_ne_one hp0
  refine ⟨hh_pos, fun L' => ?_⟩
  have hne0 : (h == 0) = false := by
    cases h with
    | zero => omega
    | succ _ => rfl
  have checkG : ∀ g : Nat,
      Goldilocks.toZMod (selG (trace g)) + Goldilocks.toZMod (selBInit (trace g)) = 1 →
      selG (trace g) = 1 ∨ selBInit (trace g) = 1 := fun g hsum => by
    rcases (hPart g).1 with h0 | h1
    · rcases (hPart g).2 with h2 | h3
      · exfalso
        rw [h0, h2, Goldilocks.toZMod_zero, add_zero] at hsum
        exact zero_ne_one hsum
      · exact Or.inr h3
    · exact Or.inl h1
  rcases pred_lanes_cover_fin4 h L L' with hA | hB | hC | hD
  · have hp := hpred 0; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piA h L.val).1 (piA h L.val).2 := by rw [← hA]
    rw [hEq]; exact checkG _ hp
  · have hp := hpred 1; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piB h L.val).1 (piB h L.val).2 := by rw [← hB]
    rw [hEq]; exact checkG _ hp
  · have hp := hpred 2; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piC h L.val).1 (piC h L.val).2 := by rw [← hC]
    rw [hEq]; exact checkG _ hp
  · have hp := hpred 3; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piD h L.val).1 (piD h L.val).2 := by rw [← hD]
    rw [hEq]; exact checkG _ hp

/-- **P0-1 `s_B_fin` Predecessor Soundness (`w_shift[32..36]`):**
If `(h, L)` executes `s_B_fin = 1` and `b2FinPredResiduals` vanish with `shiftInAt trace h L`, then:
1. `1 ≤ h` (`h = 0` wrap-around is impossible!), AND
2. ALL 4 lanes of half-round `h - 1` strictly execute `selG = 1` (eliminating `s_DagAuth`/`s_E`/`s_Lut`
   substitution at `h_init + 24`!). -/
theorem b2Fin_pred_sound (trace : Nat → MacroRow Goldilocks) (h : Nat) (L : Fin 4)
    (hsBF : selBFin (trace (macroIdx h L.val)) = 1)
    (hRes : ∀ r ∈ b2FinPredResiduals (trace (macroIdx h L.val)) (shiftInAt trace h L.val),
      r = Goldilocks.zero) :
    1 ≤ h ∧ ∀ L' : Fin 4, selG (trace (macroIdx (h - 1) L'.val)) = 1 := by
  have hpred : ∀ r : Fin 4, (shiftInAt trace h L.val).sGPrev r = 1 := fun r => by
    have hr := hRes _ (by
      unfold b2FinPredResiduals
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
    have hz := congrArg Goldilocks.toZMod hr
    rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero,
      (toZMod_eq_one_iff _).mpr hsBF, one_mul] at hz
    exact (toZMod_eq_one_iff _).mp (by linear_combination -hz)
  have hh_pos : 1 ≤ h := by
    by_contra hlt
    have h0 : h = 0 := by omega
    subst h0
    have hp0 := congrArg Goldilocks.toZMod (hpred 0)
    simp only [shiftInAt, beq_self_eq_true, ↓reduceIte, Goldilocks.toZMod_zero,
      Goldilocks.toZMod_one] at hp0
    exact zero_ne_one hp0
  refine ⟨hh_pos, fun L' => ?_⟩
  have hne0 : (h == 0) = false := by
    cases h with
    | zero => omega
    | succ _ => rfl
  rcases pred_lanes_cover_fin4 h L L' with hA | hB | hC | hD
  · have hp := hpred 0; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piA h L.val).1 (piA h L.val).2 := by rw [← hA]
    rw [hEq]; exact hp
  · have hp := hpred 1; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piB h L.val).1 (piB h L.val).2 := by rw [← hB]
    rw [hEq]; exact hp
  · have hp := hpred 2; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piC h L.val).1 (piC h L.val).2 := by rw [← hC]
    rw [hEq]; exact hp
  · have hp := hpred 3; simp only [shiftInAt, hne0, Bool.false_eq_true, ↓reduceIte] at hp
    have hEq : macroIdx (h - 1) L'.val = macroIdx (piD h L.val).1 (piD h L.val).2 := by rw [← hD]
    rw [hEq]; exact hp

/-- **Helium QC P0-1 Complete Closure Theorem (`p0_1_blake2b_unbroken_26_step_chains`):**
Across BOTH `CoreChipAir` v2 (`Hop 3`) and `WhirVerAir` (`Hop 4` / `Hop 4a` / `Hop 4b`), whenever:
1. Top-level selectors `(selG, selBInit, selBFin)` are mutually exclusive Boolean bits,
2. Every `s_G` row satisfies `gCallResiduals = 0` and every `s_B_fin` row satisfies
   `b2FinPredResiduals = 0` under `shiftInAt trace h L` (`w_shift[32..40]`), AND
3. Hypothesis `hCarry` holds (capturing the `TAG_B2_HCARRY` LogUp pairing between `B2Init(h, L)`
   and `B2Fin(h + 25, L)`, `B2Fin(h + 25, (L+1)%4)` for all `h < HMax`; extracting `hCarry` from
   `Model.Balanced` over `b2InitLeaves`/`b2FinLeaves` is an explicit bus-extraction boundary),
then EVERY `B2Fin(hFin, L₀)` row (`hFin < HMax`) forces an **unbroken, all-4-lane 26-step
`B2Init(hFin - 25) → 24×G(hFin - 24 .. hFin - 1) → B2Fin(hFin)` chain**, closing P0-1 algebraically! -/
theorem p0_1_blake2b_unbroken_26_step_chains (HMax : Nat) (trace : Nat → MacroRow Goldilocks)
    (hPart : ∀ g,
      (selG (trace g) = 0 ∨ selG (trace g) = 1) ∧
      (selBInit (trace g) = 0 ∨ selBInit (trace g) = 1) ∧
      (selBFin (trace g) = 0 ∨ selBFin (trace g) = 1) ∧
      ¬(selG (trace g) = 1 ∧ selBFin (trace g) = 1) ∧
      ¬(selBInit (trace g) = 1 ∧ selBFin (trace g) = 1))
    (hGPred : ∀ h (L : Fin 4), selG (trace (macroIdx h L.val)) = 1 →
      ∀ r ∈ gCallResiduals inv2_32Base (trace (macroIdx h L.val)) (shiftInAt trace h L.val),
        r = Goldilocks.zero)
    (hBFPred : ∀ h (L : Fin 4), selBFin (trace (macroIdx h L.val)) = 1 →
      ∀ r ∈ b2FinPredResiduals (trace (macroIdx h L.val)) (shiftInAt trace h L.val),
        r = Goldilocks.zero)
    (hCarry : ∀ h < HMax, ∀ L : Fin 4,
      (selBInit (trace (macroIdx h L.val)) = 1 →
        h + 25 < HMax ∧
        selBFin (trace (macroIdx (h + 25) L.val)) = 1 ∧
        selBFin (trace (macroIdx (h + 25) ((L.val + 1) % 4))) = 1) ∧
      (selBFin (trace (macroIdx h L.val)) = 1 →
        25 ≤ h ∧
        selBInit (trace (macroIdx (h - 25) L.val)) = 1 ∧
        selBInit (trace (macroIdx (h - 25) ((L.val + 3) % 4))) = 1)) :
    ∀ hFin < HMax, ∀ L₀ : Fin 4, selBFin (trace (macroIdx hFin L₀.val)) = 1 →
      25 ≤ hFin ∧
      (∀ L : Fin 4, selBInit (trace (macroIdx (hFin - 25) L.val)) = 1) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 24 → ∀ L : Fin 4, selG (trace (macroIdx (hFin - 25 + k) L.val)) = 1) ∧
      (∀ L : Fin 4, selBFin (trace (macroIdx hFin L.val)) = 1) := by
  -- Strong downward induction on `d = HMax - hInit` for every `B2Init(hInit, L)`!
  have hMain : ∀ d : Nat, ∀ hInit < HMax, HMax - hInit = d →
      (∃ L : Fin 4, selBInit (trace (macroIdx hInit L.val)) = 1) →
      hInit + 25 < HMax ∧
      (∀ L : Fin 4, selBInit (trace (macroIdx hInit L.val)) = 1) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 24 → ∀ L : Fin 4, selG (trace (macroIdx (hInit + k) L.val)) = 1) ∧
      (∀ L : Fin 4, selBFin (trace (macroIdx (hInit + 25) L.val)) = 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hInit hhLt hd ⟨L0, hBI0⟩
      -- Step 1: 4-cycle via `TAG_B2_HCARRY` forces all 4 lanes at `hInit` (`B2Init`) & `hInit+25` (`B2Fin`)
      have hStep : ∀ L : Fin 4, selBInit (trace (macroIdx hInit L.val)) = 1 →
          hInit + 25 < HMax ∧
          selBFin (trace (macroIdx (hInit + 25) L.val)) = 1 ∧
          selBInit (trace (macroIdx hInit ((L.val + 1) % 4))) = 1 := by
        intro L hBL
        obtain ⟨hlt25, hBF, hBFp1⟩ := (hCarry hInit hhLt L).1 hBL
        let hLp1 : Fin 4 := ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
        obtain ⟨_, hBIp1, _⟩ := (hCarry (hInit + 25) hlt25 hLp1).2 hBFp1
        have hsub : hInit + 25 - 25 = hInit := by omega
        rw [hsub] at hBIp1
        exact ⟨hlt25, hBF, hBIp1⟩
      obtain ⟨hlt25, hBF0, hBI1⟩ := hStep L0 hBI0
      let hL1 : Fin 4 := ⟨(L0.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨_, hBF1, hBI2⟩ := hStep hL1 hBI1
      let hL2 : Fin 4 := ⟨(hL1.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨_, hBF2, hBI3⟩ := hStep hL2 hBI2
      let hL3 : Fin 4 := ⟨(hL2.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨_, hBF3, _⟩ := hStep hL3 hBI3
      have hAllBI : ∀ L : Fin 4, selBInit (trace (macroIdx hInit L.val)) = 1 := by
        intro L
        fin_cases L0 <;> fin_cases L <;>
          first | exact hBI0 | exact hBI1 | exact hBI2 | exact hBI3 |
                  (simpa [hL1, hL2, hL3] using hBI0) | (simpa [hL1, hL2, hL3] using hBI1) |
                  (simpa [hL1, hL2, hL3] using hBI2) | (simpa [hL1, hL2, hL3] using hBI3)
      have hAllBF : ∀ L : Fin 4, selBFin (trace (macroIdx (hInit + 25) L.val)) = 1 := by
        intro L
        fin_cases L0 <;> fin_cases L <;>
          first | exact hBF0 | exact hBF1 | exact hBF2 | exact hBF3 |
                  (simpa [hL1, hL2, hL3] using hBF0) | (simpa [hL1, hL2, hL3] using hBF1) |
                  (simpa [hL1, hL2, hL3] using hBF2) | (simpa [hL1, hL2, hL3] using hBF3)
      -- Step 2: No `B2Init` can lie strictly inside `(hInit, hInit + 25)` (by strong IH on `HMax - h'`!)
      have hNoMidBI : ∀ h' : Nat, hInit < h' → h' < hInit + 25 →
          ∀ L : Fin 4, selBInit (trace (macroIdx h' L.val)) ≠ 1 := by
        intro h' hgt hlt L hBI'
        have hh'Lt : h' < HMax := by omega
        have hd' : HMax - h' < d := by omega
        obtain ⟨_, _, hGs', _⟩ := ih (HMax - h') hd' h' hh'Lt rfl ⟨L, hBI'⟩
        have hk1 : 1 ≤ hInit + 25 - h' := by omega
        have hk24 : hInit + 25 - h' ≤ 24 := by omega
        have hG25 := hGs' (hInit + 25 - h') hk1 hk24 ⟨0, by decide⟩
        have hEq25 : h' + (hInit + 25 - h') = hInit + 25 := by omega
        rw [hEq25] at hG25
        exact (hPart _).2.2.2.1 ⟨hG25, hAllBF ⟨0, by decide⟩⟩
      -- Step 3: Walk downward from `k = 24` to `k = 1` using `b2Fin_pred_sound` & `gCall_pred_sound`!
      have hWalk : ∀ j : Nat, j ≤ 23 →
          ∀ L : Fin 4, selG (trace (macroIdx (hInit + (24 - j)) L.val)) = 1 := by
        intro j
        induction j with
        | zero =>
          intro _ L
          have hBF := hAllBF ⟨0, by decide⟩
          have hP := (b2Fin_pred_sound trace (hInit + 25) ⟨0, by decide⟩ hBF
            (hBFPred _ _ hBF)).2 L
          have hEq : hInit + 25 - 1 = hInit + (24 - 0) := by omega
          rw [← hEq]; exact hP
        | succ j' ihj =>
          intro hj L
          have hGprev := ihj (by omega) ⟨0, by decide⟩
          have hP := (gCall_pred_sound trace (hInit + (24 - j')) ⟨0, by decide⟩ hGprev
            (hGPred _ _ hGprev) (fun g => ⟨(hPart g).1, (hPart g).2.1⟩)).2 L
          have hEq : hInit + (24 - j') - 1 = hInit + (24 - (j' + 1)) := by omega
          rw [hEq] at hP
          rcases hP with hG | hBI
          · exact hG
          · exact absurd hBI (hNoMidBI (hInit + (24 - (j' + 1))) (by omega) (by omega) L)
      refine ⟨hlt25, hAllBI, ?_, hAllBF⟩
      intro k hk1 hk24 L
      have hw := hWalk (24 - k) (by omega) L
      have hEq : hInit + (24 - (24 - k)) = hInit + k := by omega
      rw [hEq] at hw
      exact hw
  intro hFin hFinLt L₀ hBF
  obtain ⟨h25, hBI, _⟩ := (hCarry hFin hFinLt L₀).2 hBF
  obtain ⟨_, hAllBI, hAllG, hAllBF⟩ := hMain (HMax - (hFin - 25)) (hFin - 25) (by omega) rfl ⟨L₀, hBI⟩
  have hAdd : hFin - 25 + 25 = hFin := by omega
  rw [hAdd] at hAllBF
  exact ⟨h25, hAllBI, hAllG, hAllBF⟩

/-! ## 6. Routing Kernel Boolean Correctness (`eqBit`, `rotP1`, `rotM1`, `laneOfBits`) -/

/-- `eqBit` acts as the Kronecker delta on `{0, 1} × {0, 1}`. -/
theorem eqBit_bool (a b : Bool) :
    eqBit (if a then GoldilocksExt5.one else GoldilocksExt5.zero)
          (if b then GoldilocksExt5.one else GoldilocksExt5.zero) =
      if a = b then GoldilocksExt5.one else GoldilocksExt5.zero := by
  cases a <;> cases b <;> decide

/-- `rotP1` acts as the exact Kronecker delta for `yL = (zL + 1) % 4` on Boolean 2-bit lanes. -/
theorem rotP1_bool (z0 z1 y0 y1 : Bool) :
    let zL := (if z0 then 1 else 0) + 2 * (if z1 then 1 else 0)
    let yL := (if y0 then 1 else 0) + 2 * (if y1 then 1 else 0)
    let bit (b : Bool) := if b then GoldilocksExt5.one else GoldilocksExt5.zero
    rotP1 (bit z0) (bit z1) (bit y0) (bit y1) =
      if yL = (zL + 1) % 4 then GoldilocksExt5.one else GoldilocksExt5.zero := by
  cases z0 <;> cases z1 <;> cases y0 <;> cases y1 <;> decide

/-- `rotM1` acts as the exact Kronecker delta for `yL = (zL + 3) % 4` on Boolean 2-bit lanes. -/
theorem rotM1_bool (z0 z1 y0 y1 : Bool) :
    let zL := (if z0 then 1 else 0) + 2 * (if z1 then 1 else 0)
    let yL := (if y0 then 1 else 0) + 2 * (if y1 then 1 else 0)
    let bit (b : Bool) := if b then GoldilocksExt5.one else GoldilocksExt5.zero
    rotM1 (bit z0) (bit z1) (bit y0) (bit y1) =
      if yL = (zL + 3) % 4 then GoldilocksExt5.one else GoldilocksExt5.zero := by
  cases z0 <;> cases z1 <;> cases y0 <;> cases y1 <;> decide

/-- `laneRotP1OfBits` equals `(L + 1) % 4` on every Boolean 2-bit lane `(x2, x3)`. -/
theorem laneRotP1OfBits_bool (b2 b3 : Bool) :
    let L := (if b2 then 1 else 0) + 2 * (if b3 then 1 else 0)
    let arr : Array Goldilocks :=
      #[if b2 then Goldilocks.one else Goldilocks.zero,
        if b3 then Goldilocks.one else Goldilocks.zero]
    laneRotP1OfBits arr = Goldilocks.ofNat ((L + 1) % 4) := by
  cases b2 <;> cases b3 <;> decide

/-- **Helium QC P2-3 Closure:** `blake2bSigma` (used in `msgScheduleLeaves`) and `sigmaIdx`
(used in `ValidBlake2bCompression`) are identically equal on all `12` RFC 7693 rounds × `16` slots. -/
theorem blake2bSigma_eq_sigmaIdx (r : Fin 12) (idx : Fin 16) :
    blake2bSigma r.val idx.val = sigmaIdx r.val idx := by
  fin_cases r <;> fin_cases idx <;> decide

/-! ## 7. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.blake2bSigma_eq_sigmaIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blake2bSigma_eq_sigmaIdx

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.xorLutTriple_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xorLutTriple_sound

/-- info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.carry4Table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms carry4Table_sound

/-- info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.add3_carry_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add3_carry_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.rotr63_split7_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotr63_split7_sound

/-- info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.gCall_refines_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gCall_refines_mix

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.b2Init_boundary_implies_iv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms b2Init_boundary_implies_iv

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.blake2b512Air_refines_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blake2b512Air_refines_compress

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.blake2b512Air_refines_certiBlake2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blake2b512Air_refines_certiBlake2b

/--
info: 'Cryptix.CertiWHIR.Exec.Blake2b512AirSound.p0_1_blake2b_unbroken_26_step_chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p0_1_blake2b_unbroken_26_step_chains

end Cryptix.CertiWHIR.Exec.Blake2b512AirSound
