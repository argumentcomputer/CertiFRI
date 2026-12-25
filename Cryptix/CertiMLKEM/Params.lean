/-
  NIST FIPS 203 (ML-KEM) parameter sets, exact key/ciphertext sizes, and
  constant-time byte/word primitives.

  Covers `ML-KEM-768` (Category 3) and `ML-KEM-1024` (Category 5).
  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLKEM

/-! ## Global FIPS 203 Ring Constants -/

/-- Prime modulus `q = 3329 = 2^8 * 13 + 1`. -/
def q : Nat := 3329
def qU32 : UInt32 := 3329
def qU64 : UInt64 := 3329

/-- Polynomial degree `n = 256` (`ℤ_q[X] / (X^256 + 1)`). -/
def n : Nat := 256

/-- Primitive 256th root of unity modulo `3329`: `ζ = 17` (`17^128 ≡ -1 mod 3329`). -/
def zeta : Nat := 17

/-- Inverse of `128` modulo `3329`: `128 * 3303 ≡ 1 (mod 3329)`. -/
def inv128 : UInt32 := 3303

/-- Barrett multiplier `⌊2^26 / 3329⌋ = 20158` (exact for all `a < 2^26`). -/
def barrettShift : UInt64 := 26
def barrettM : UInt64 := 20158

/-- Barrett multiplier `⌊2^32 / 3329⌋ = 1290167` (exact for `Compress_d` division). -/
def compShift : UInt64 := 32
def compM : UInt64 := 1290167

/-- Shared-secret length in bytes (`32`). -/
def ssSize : Nat := 32

/-! ## Parameter Set Definitions -/

/-- FIPS 203 ML-KEM parameter set. -/
structure Params where
  k : Nat
  eta1 : Nat
  eta2 : Nat
  du : Nat
  dv : Nat
  deriving BEq, DecidableEq, Inhabited

namespace Params

/-- Size of `dk_PKE` (`384 * k` bytes). -/
@[inline] def dkPkeSize (p : Params) : Nat := 384 * p.k
/-- Size of encapsulation key `ek` (`384 * k + 32` bytes). -/
@[inline] def ekSize (p : Params) : Nat := 384 * p.k + 32
/-- Size of decapsulation key `dk` (`768 * k + 96` bytes). -/
@[inline] def dkSize (p : Params) : Nat := 768 * p.k + 96
/-- Size of `c1 = ByteEncode_{du}(Compress_{du}(u))`. -/
@[inline] def c1Size (p : Params) : Nat := 32 * p.du * p.k
/-- Size of `c2 = ByteEncode_{dv}(Compress_{dv}(v))`. -/
@[inline] def c2Size (p : Params) : Nat := 32 * p.dv
/-- Size of ciphertext `c = c1 || c2`. -/
@[inline] def ctSize (p : Params) : Nat := 32 * (p.du * p.k + p.dv)

end Params

/-- FIPS 203 Table 2: `ML-KEM-768` (NIST Category 3). -/
def mlKem768 : Params :=
  { k := 3, eta1 := 2, eta2 := 2, du := 10, dv := 4 }

/-- FIPS 203 Table 2: `ML-KEM-1024` (NIST Category 5). -/
def mlKem1024 : Params :=
  { k := 4, eta1 := 2, eta2 := 2, du := 11, dv := 5 }

theorem mlKem768_sizes :
    mlKem768.ekSize = 1184 ∧ mlKem768.dkSize = 2400 ∧ mlKem768.ctSize = 1088 := by
  decide

theorem mlKem1024_sizes :
    mlKem1024.ekSize = 1568 ∧ mlKem1024.dkSize = 3168 ∧ mlKem1024.ctSize = 1568 := by
  decide

/-! ## Branchless Constant-Time Helpers -/

/-- Branchless constant-time select on `UInt32`: returns `a` if `flag == 1`, `b` if `flag == 0`.
    In general, masks by `0 - (flag &&& 1)`. -/
@[inline] def ctSelectU32 (flag a b : UInt32) : UInt32 :=
  let mask := (0 : UInt32) - (flag &&& 1)
  b ^^^ (mask &&& (a ^^^ b))

/-- Branchless constant-time select on `UInt8`: returns `a` if `flag == 1`, `b` if `flag == 0`. -/
@[inline] def ctSelectU8 (flag a b : UInt8) : UInt8 :=
  let mask := (0 : UInt8) - (flag &&& 1)
  b ^^^ (mask &&& (a ^^^ b))

/-- Branchless byte equality indicator: returns `1` if `a == b`, else `0`. -/
@[inline] def ctEqU8 (a b : UInt8) : UInt8 :=
  let x := a ^^^ b
  -- Fold bits down to bit 0: zero iff `a == b`.
  let x := x ||| (x >>> 4)
  let x := x ||| (x >>> 2)
  let x := x ||| (x >>> 1)
  (x &&& 1) ^^^ 1

/-- Branchless constant-time byte-array equality returning `1` iff equal (same size and bytes),
    else `0`. Never exits early on mismatch. -/
def ctEqBytes (a b : ByteArray) : UInt8 :=
  if a.size != b.size then 0
  else
    let diff := Id.run do
      let mut acc : UInt8 := 0
      for i in [0:a.size] do
        let ba := if h : i < a.size then a[i]'h else 0
        let bb := if h : i < b.size then b[i]'h else 0
        acc := acc ||| (ba ^^^ bb)
      return acc
    ctEqU8 diff 0

/-- Branchless constant-time select between two equal-length byte arrays:
    returns `a` if `flag == 1`, `b` if `flag == 0`. -/
def ctSelectBytes (flag : UInt8) (a b : ByteArray) : ByteArray :=
  let len := a.size
  let arr := Array.ofFn (n := len) fun i =>
    let ba := if h : i.val < a.size then a[i.val]'h else 0
    let bb := if h : i.val < b.size then b[i.val]'h else 0
    ctSelectU8 flag ba bb
  ByteArray.mk arr

theorem ctSelectBytes_size (flag : UInt8) (a b : ByteArray) :
    (ctSelectBytes flag a b).size = a.size := by
  unfold ctSelectBytes
  rw [← ByteArray.size_data]
  simp

theorem ctSelectU8_one (a b : UInt8) : ctSelectU8 1 a b = a := by
  unfold ctSelectU8
  apply UInt8.toNat_inj.mp
  have h1 : ((1 : UInt8) &&& 1) = 1 := by decide
  have hm : ((0 : UInt8) - 1) = 0xFF := by decide
  rw [h1, hm, UInt8.toNat_xor, UInt8.toNat_and, UInt8.toNat_xor]
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hm_val : (0xFF : UInt8).toNat = 255 := rfl
  rw [hm_val]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and]
  by_cases hi : i < 8
  · have h255 : (255 : Nat).testBit i = true := by
      have : 255 = 2 ^ 8 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
    rw [h255, Bool.true_and]
    cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl
  · have hta : a.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have htb : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
    simp [hta, htb]

theorem ctSelectU8_zero (a b : UInt8) : ctSelectU8 0 a b = b := by
  simp [ctSelectU8]

end Cryptix.CertiMLKEM
