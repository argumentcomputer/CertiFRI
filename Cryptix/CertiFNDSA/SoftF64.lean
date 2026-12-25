/-
  Pure-`UInt64`, zero-hardware-FP, constant-time IEEE-754 binary64 arithmetic
  (`SoftF64`) for `Cryptix.CertiFNDSA`.

  Every arithmetic operation (`add`, `sub`, `mul`, `div`, `sqrt`, `neg`, `abs`,
  `half`, `double`, `lt`, `ofInt64`, `floorInt64`, `rintInt64`, `truncInt64`,
  `truncUInt64`, `fprExpmP63`) is implemented purely via branchless `UInt64`
  bit/integer operations with exact IEEE-754 round-to-nearest-even semantics
  on all finite binary64 numbers (including subnormals and signed zeros),
  with ZERO hardware binary64 instructions and ZERO data-dependent branches.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.CertiFNDSA.Params

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiFNDSA.SoftF64

open Cryptix.CertiFNDSA

/-! ## Core Representation & Standard Binary64 Constants -/

/-- IEEE-754 binary64 value stored purely as its 64-bit bit pattern. -/
structure SoftF64 where
  bits : UInt64
  deriving BEq, DecidableEq, Inhabited, Repr

@[inline] def ofBits (u : UInt64) : SoftF64 := ⟨u⟩

def zero     : SoftF64 := ⟨0x0000000000000000⟩
def negZero  : SoftF64 := ⟨0x8000000000000000⟩
def one      : SoftF64 := ⟨0x3ff0000000000000⟩
def negOne   : SoftF64 := ⟨0xbff0000000000000⟩
def halfC    : SoftF64 := ⟨0x3fe0000000000000⟩
def two      : SoftF64 := ⟨0x4000000000000000⟩
/-- `2^63` in binary64 (`9223372036854775808.0`). -/
def twoPow63 : SoftF64 := ⟨0x43e0000000000000⟩
/-- `ln(2) ≈ 0.6931471805599453`. -/
def ln2      : SoftF64 := ⟨0x3fe62e42fefa39ef⟩
/-- `1 / ln(2) ≈ 1.4426950408889634`. -/
def invLn2   : SoftF64 := ⟨0x3ff71547652b82fe⟩
/-- `1 / (2 * 1.8205^2) ≈ 0.15086504887537272` (`σ_max = 1.8205`). -/
def inv2SigmaMaxSq : SoftF64 := ⟨0x3fc34f8bc183bbc2⟩
/-- `1 / 12289` in binary64. -/
def invQ     : SoftF64 := ⟨0x3f1554e39097a782⟩

/-! ## Exact 64×64 → 128-bit Unsigned Multiplication -/

/-- 128-bit unsigned integer as `(hi, lo)` pair of `UInt64`. -/
structure U128 where
  hi : UInt64
  lo : UInt64
  deriving BEq, DecidableEq, Inhabited

def U128.toNat (v : U128) : Nat :=
  v.hi.toNat * 2 ^ 64 + v.lo.toNat

/-- Exact branchless 64×64 → 128-bit product via 32-bit halves. -/
@[inline] def mul64 (x y : UInt64) : U128 :=
  let m : UInt64 := 0xFFFFFFFF
  let x0 := x &&& m
  let x1 := x >>> 32
  let y0 := y &&& m
  let y1 := y >>> 32
  let p00 := x0 * y0
  let p01 := x0 * y1
  let p10 := x1 * y0
  let p11 := x1 * y1
  let mid := (p00 >>> 32) + (p01 &&& m) + (p10 &&& m)
  ⟨p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32), (mid <<< 32) + (p00 &&& m)⟩

/-- Compute `⌊x * y / 2^63⌋` exactly via `mul64` (branchless). -/
@[inline] def mul64Hi63 (x y : UInt64) : UInt64 :=
  let p := mul64 x y
  (p.hi <<< 1) ||| (p.lo >>> 63)

private theorem mask32_toNat (x : UInt64) :
    (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem shr32_toNat (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [h32, Nat.shiftRight_eq_div_pow]

private theorem add_toNat_lt64 (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem mul_toNat_lt64 (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

private theorem mul32_lt64 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a * b < 2 ^ 64 := by
  have h1 : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact Nat.lt_of_le_of_lt h1 (by decide)

private theorem mul64_split_nat (x1 x0 y1 y0 : Nat) :
    let p00 := x0 * y0
    let p01 := x0 * y1
    let p10 := x1 * y0
    let p11 := x1 * y1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) * 2 ^ 64 +
      ((mid % 2 ^ 32) * 2 ^ 32 + p00 % 2 ^ 32) =
      (x1 * 2 ^ 32 + x0) * (y1 * 2 ^ 32 + y0) := by
  intro p00 p01 p10 p11 mid
  have e1 := Nat.div_add_mod p00 (2 ^ 32)
  have e2 := Nat.div_add_mod p01 (2 ^ 32)
  have e3 := Nat.div_add_mod p10 (2 ^ 32)
  have e4 := Nat.div_add_mod mid (2 ^ 32)
  have hm : mid = p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32 := rfl
  have e64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [e64]
  calc (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) +
         (mid % 2 ^ 32 * 2 ^ 32 + p00 % 2 ^ 32)
      = (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) +
        (2 ^ 32 * (mid / 2 ^ 32) + mid % 2 ^ 32) * 2 ^ 32 + p00 % 2 ^ 32 := by
          simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
    _ = (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) +
        mid * 2 ^ 32 + p00 % 2 ^ 32 := by rw [e4]
    _ = p11 * (2 ^ 32 * 2 ^ 32) +
        (2 ^ 32 * (p01 / 2 ^ 32) + p01 % 2 ^ 32) * 2 ^ 32 +
        (2 ^ 32 * (p10 / 2 ^ 32) + p10 % 2 ^ 32) * 2 ^ 32 +
        (2 ^ 32 * (p00 / 2 ^ 32) + p00 % 2 ^ 32) := by
          rw [hm]; simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
    _ = p11 * (2 ^ 32 * 2 ^ 32) + p01 * 2 ^ 32 + p10 * 2 ^ 32 + p00 := by
          rw [e1, e2, e3]
    _ = (x1 * 2 ^ 32 + x0) * (y1 * 2 ^ 32 + y0) := by
          simp only [p00, p01, p10, p11, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; ac_rfl

/-- Exactness of 64×64 → 128-bit multiplication. -/
theorem mul64_toNat (x y : UInt64) : (mul64 x y).toNat = x.toNat * y.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hx0 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy0 : y.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have e64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have hx1 : x.toNat / 2 ^ 32 < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [e64]; exact hx)
  have hy1 : y.toNat / 2 ^ 32 < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [e64]; exact hy)
  have h00 : ((x &&& (0xFFFFFFFF : UInt64)) * (y &&& (0xFFFFFFFF : UInt64))).toNat =
      (x.toNat % 2 ^ 32) * (y.toNat % 2 ^ 32) := by
    rw [mul_toNat_lt64, mask32_toNat, mask32_toNat]
    rw [mask32_toNat, mask32_toNat]; exact mul32_lt64 _ _ hx0 hy0
  have h01 : ((x &&& (0xFFFFFFFF : UInt64)) * (y >>> (32 : UInt64))).toNat =
      (x.toNat % 2 ^ 32) * (y.toNat / 2 ^ 32) := by
    rw [mul_toNat_lt64, mask32_toNat, shr32_toNat]
    rw [mask32_toNat, shr32_toNat]; exact mul32_lt64 _ _ hx0 hy1
  have h10 : ((x >>> (32 : UInt64)) * (y &&& (0xFFFFFFFF : UInt64))).toNat =
      (x.toNat / 2 ^ 32) * (y.toNat % 2 ^ 32) := by
    rw [mul_toNat_lt64, shr32_toNat, mask32_toNat]
    rw [shr32_toNat, mask32_toNat]; exact mul32_lt64 _ _ hx1 hy0
  have h11 : ((x >>> (32 : UInt64)) * (y >>> (32 : UInt64))).toNat =
      (x.toNat / 2 ^ 32) * (y.toNat / 2 ^ 32) := by
    rw [mul_toNat_lt64, shr32_toNat, shr32_toNat]
    rw [shr32_toNat, shr32_toNat]; exact mul32_lt64 _ _ hx1 hy1
  have hsplit := mul64_split_nat (x.toNat / 2 ^ 32) (x.toNat % 2 ^ 32)
    (y.toNat / 2 ^ 32) (y.toNat % 2 ^ 32)
  dsimp only at hsplit
  have ex' : x.toNat / 2 ^ 32 * 2 ^ 32 + x.toNat % 2 ^ 32 = x.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x.toNat (2 ^ 32)
  have ey' : y.toNat / 2 ^ 32 * 2 ^ 32 + y.toNat % 2 ^ 32 = y.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod y.toNat (2 ^ 32)
  rw [ex', ey'] at hsplit
  unfold mul64 U128.toNat
  dsimp only
  generalize (x &&& (0xFFFFFFFF : UInt64)) * (y &&& (0xFFFFFFFF : UInt64)) = p00 at h00 ⊢
  generalize (x &&& (0xFFFFFFFF : UInt64)) * (y >>> (32 : UInt64)) = p01 at h01 ⊢
  generalize (x >>> (32 : UInt64)) * (y &&& (0xFFFFFFFF : UInt64)) = p10 at h10 ⊢
  generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p11 at h11 ⊢
  rw [← h00, ← h01, ← h10, ← h11] at hsplit
  have a1 : p00.toNat / 2 ^ 32 < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [e64]; exact p00.toNat_lt)
  have a2 : p01.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have a3 : p10.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have s1 : ((p00 >>> (32 : UInt64)) + (p01 &&& (0xFFFFFFFF : UInt64))).toNat =
      p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 := by
    rw [add_toNat_lt64 _ _ (by rw [shr32_toNat, mask32_toNat]; omega), shr32_toNat, mask32_toNat]
  have hm : ((p00 >>> (32 : UInt64)) + (p01 &&& (0xFFFFFFFF : UInt64)) +
      (p10 &&& (0xFFFFFFFF : UInt64))).toNat =
      p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 := by
    rw [add_toNat_lt64 _ _ (by rw [s1, mask32_toNat]; omega), s1, mask32_toNat]
  generalize (p00 >>> (32 : UInt64)) + (p01 &&& (0xFFFFFFFF : UInt64)) +
    (p10 &&& (0xFFFFFFFF : UInt64)) = mid at hm ⊢
  rw [← hm] at hsplit
  have hlo : ((mid <<< (32 : UInt64)) + (p00 &&& (0xFFFFFFFF : UInt64))).toNat =
      (mid.toNat % 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by
    have eShl : (mid <<< (32 : UInt64)).toNat = (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft]
      have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
      rw [h32, Nat.shiftLeft_eq]
      have e64' : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      rw [e64', Nat.mul_mod_mul_right]
    have hm' : mid.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hp00' : p00.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [add_toNat_lt64, eShl, mask32_toNat]
    rw [eShl, mask32_toNat]
    have hbd : (mid.toNat % 2 ^ 32) * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hlo]
  have hxy : x.toNat * y.toNat < 2 ^ 128 := by
    have h1 : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.lt_of_le_of_lt h1 (by decide)
  have hH : p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 < 2 ^ 64 := by
    cases Nat.lt_or_ge (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32) (2 ^ 64) with
    | inl hlt => exact hlt
    | inr hge =>
      have hmul := Nat.mul_le_mul_right (2 ^ 64) hge
      have e128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
      omega
  have t1 : (p11 + (p01 >>> (32 : UInt64))).toNat = p11.toNat + p01.toNat / 2 ^ 32 := by
    rw [add_toNat_lt64 _ _ (by rw [shr32_toNat]; omega), shr32_toNat]
  have t2 : (p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64))).toNat =
      p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 := by
    rw [add_toNat_lt64 _ _ (by rw [t1, shr32_toNat]; omega), t1, shr32_toNat]
  rw [add_toNat_lt64 _ _ (by rw [t2, shr32_toNat]; omega), t2, shr32_toNat]
  exact hsplit

theorem mul64_comm (x y : UInt64) : mul64 x y = mul64 y x := by
  have h : (mul64 x y).toNat = (mul64 y x).toNat := by
    rw [mul64_toNat, mul64_toNat, Nat.mul_comm]
  unfold U128.toNat at h
  have hlo1 := (mul64 x y).lo.toNat_lt
  have hlo2 := (mul64 y x).lo.toNat_lt
  have hhi : (mul64 x y).hi = (mul64 y x).hi := by
    apply UInt64.toNat_inj.mp
    have hdiv := congrArg (· / 2 ^ 64) h
    have hpos : 0 < (2 : Nat) ^ 64 := by decide
    rw [Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo1, Nat.add_zero,
        Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo2, Nat.add_zero] at hdiv
    exact hdiv
  have hlo : (mul64 x y).lo = (mul64 y x).lo := by
    apply UInt64.toNat_inj.mp
    have hmod := congrArg (· % 2 ^ 64) h
    rw [Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt hlo1,
        Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt hlo2] at hmod
    exact hmod
  cases h1 : mul64 x y
  cases h2 : mul64 y x
  simp only [h1, h2] at hhi hlo
  rw [hhi, hlo]

/-! ## Branchless Binary64 Normalization, Sticky Shift, Unpack & Pack -/

/-- Branchless left-normalization: shifts non-zero `x` left into `[2^63, 2^64)`,
    returning `(xNorm, shift)`. Returns `(0, 63)` when `x = 0`. -/
@[inline] def norm64 (x : UInt64) : UInt64 × UInt64 :=
  let m32 := ~~~(nzMask64 (x &&& 0xFFFFFFFF00000000))
  let x := ctSelect64 m32 (x <<< 32) x
  let sh : UInt64 := 32 &&& m32
  let m16 := ~~~(nzMask64 (x &&& 0xFFFF000000000000))
  let x := ctSelect64 m16 (x <<< 16) x
  let sh := sh + (16 &&& m16)
  let m8 := ~~~(nzMask64 (x &&& 0xFF00000000000000))
  let x := ctSelect64 m8 (x <<< 8) x
  let sh := sh + (8 &&& m8)
  let m4 := ~~~(nzMask64 (x &&& 0xF000000000000000))
  let x := ctSelect64 m4 (x <<< 4) x
  let sh := sh + (4 &&& m4)
  let m2 := ~~~(nzMask64 (x &&& 0xC000000000000000))
  let x := ctSelect64 m2 (x <<< 2) x
  let sh := sh + (2 &&& m2)
  let m1 := ~~~(nzMask64 (x &&& 0x8000000000000000))
  let x := ctSelect64 m1 (x <<< 1) x
  let sh := sh + (1 &&& m1)
  (x, sh)

/-- Branchless right-shift by `d` (any `UInt64`) with sticky bit ORed into bit 0. -/
@[inline] def shrSticky (m d : UInt64) : UInt64 :=
  let lt64 := ultMask64 d 64
  let dc := d &&& (63 : UInt64)
  let q := (m >>> dc) &&& lt64
  let remMask := ctSelect64 lt64 (((1 : UInt64) <<< dc) - (1 : UInt64)) 0xFFFFFFFFFFFFFFFF
  let rem := m &&& remMask
  q ||| nzBit64 rem

/-- Unpack finite binary64 `u` into `(signBit ∈ {0,1}, exp64, sig53)` such that
    `value = (-1)^signBit * sig53 * 2^exp64` (exact for normals, subnormals, and `±0`). -/
@[inline] def unpackFin (u : UInt64) : UInt64 × UInt64 × UInt64 :=
  let s := u >>> (63 : UInt64)
  let be := (u >>> (52 : UInt64)) &&& (0x7FF : UInt64)
  let fr := u &&& (0x000FFFFFFFFFFFFF : UInt64)
  let isNorm := nzMask64 be
  let sig := fr ||| ((0x0010000000000000 : UInt64) &&& isNorm)
  let e := ctSelect64 isNorm (be - (1075 : UInt64)) ((0 : UInt64) - (1074 : UInt64))
  (s, e, sig)

/-- Branchless IEEE-754 binary64 round-to-nearest-even packer.
    Inputs: `s ∈ {0, 1}`, signed two's-complement exponent `e`, and 55-bit significand
    `m` (`m = 0` or `2^54 ≤ m < 2^55`, where bit 1 = guard, bit 0 = sticky)
    representing `(-1)^s * m * 2^e`. -/
@[inline] def packF64 (s e m : UInt64) : SoftF64 :=
  let be : UInt64 := e + (1077 : UInt64)
  let isSub := sltMask64 be (1 : UInt64)
  let subShift := ((1 : UInt64) - be) &&& isSub
  let mSh := shrSticky m subShift
  let q2 : UInt64 := mSh >>> (2 : UInt64)
  let inc : UInt64 := ((mSh &&& (3 : UInt64)) + (q2 &&& (1 : UInt64)) + (1 : UInt64)) >>> (2 : UInt64)
  let sig : UInt64 := q2 + inc
  let nz := nzMask64 m
  let beBase := ctSelect64 ((~~~isSub) &&& nz) (be - (1 : UInt64)) (0 : UInt64)
  let beFinal : UInt64 := beBase + (sig >>> (52 : UInt64))
  let isInf := ~~~(sltMask64 beFinal (2047 : UInt64))
  let finBits : UInt64 := (beFinal <<< (52 : UInt64)) ||| (sig &&& (0x000FFFFFFFFFFFFF : UInt64))
  let magBits := ctSelect64 isInf (0x7FF0000000000000 : UInt64) finBits
  ⟨(s <<< (63 : UInt64)) ||| magBits⟩

/-! ## Core Branchless IEEE-754 Binary64 Operations -/

/-- Exact sign negation (flips bit 63). -/
@[inline] def neg (x : SoftF64) : SoftF64 :=
  ⟨x.bits ^^^ (0x8000000000000000 : UInt64)⟩

/-- Exact absolute value (clears bit 63). -/
@[inline] def abs (x : SoftF64) : SoftF64 :=
  ⟨x.bits &&& (0x7FFFFFFFFFFFFFFF : UInt64)⟩

/-- Branchless IEEE-754 binary64 addition (exact RNE for all finite inputs). -/
@[inline] def add (x y : SoftF64) : SoftF64 :=
  let xa := x.bits &&& (0x7FFFFFFFFFFFFFFF : UInt64)
  let ya := y.bits &&& (0x7FFFFFFFFFFFFFFF : UInt64)
  let swap := ultMask64 xa ya ||| ((~~~(nzMask64 (xa ^^^ ya))) &&& ultMask64 y.bits x.bits)
  let ux := ctSelect64 swap y.bits x.bits
  let uy := ctSelect64 swap x.bits y.bits
  let (sx, ex, mx) := unpackFin ux
  let (sy, ey, my) := unpackFin uy
  let d := ex - ey
  let mx3 := mx <<< (3 : UInt64)
  let myAl := shrSticky (my <<< (3 : UInt64)) d
  let sameSign := ~~~(nzMask64 (sx ^^^ sy))
  let sum := ctSelect64 sameSign (mx3 + myAl) (mx3 - myAl)
  let (mNorm, sh) := norm64 sum
  let m55 := shrSticky mNorm (9 : UInt64)
  packF64 sx (ex + (6 : UInt64) - sh) m55

/-- Branchless IEEE-754 binary64 subtraction (`x - y = x + (-y)`). -/
@[inline] def sub (x y : SoftF64) : SoftF64 :=
  add x (neg y)

/-- Branchless IEEE-754 binary64 multiplication (exact RNE for all finite inputs). -/
@[inline] def mul (x y : SoftF64) : SoftF64 :=
  let (sx, ex, mx) := unpackFin x.bits
  let (sy, ey, my) := unpackFin y.bits
  let (mxN, shx) := norm64 mx
  let (myN, shy) := norm64 my
  let p := mul64 mxN myN
  let hiTop := sgnMask64 p.hi
  let mNorm := ctSelect64 hiTop p.hi ((p.hi <<< (1 : UInt64)) ||| (p.lo >>> (63 : UInt64)))
  let loRem := ctSelect64 hiTop p.lo (p.lo <<< (1 : UInt64))
  let sticky := nzBit64 ((mNorm &&& (0x1FF : UInt64)) ||| loRem)
  let m55 := (mNorm >>> (9 : UInt64)) ||| sticky
  let eAdj := ctSelect64 hiTop (73 : UInt64) (72 : UInt64)
  let e55 := ex + ey - shx - shy + eAdj
  packF64 (sx ^^^ sy) e55 m55

/-- Exact halving (`x / 2`). -/
@[inline] def half (x : SoftF64) : SoftF64 :=
  mul x halfC

/-- Exact doubling (`2 * x`). -/
@[inline] def double (x : SoftF64) : SoftF64 :=
  mul x two

/-- Fixed 54-step branchless restoring division loop on normalized 53-bit significands. -/
def divLoop (yu : UInt64) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, q, r => (q, r)
  | k + 1, q, r =>
    let b := r - yu
    let ge := ~~~(sgnMask64 b)
    let q' := (q <<< (1 : UInt64)) ||| (ge &&& (1 : UInt64))
    let r' := (ctSelect64 ge b r) <<< (1 : UInt64)
    divLoop yu k q' r'

/-- Branchless IEEE-754 binary64 division (exact RNE for all finite inputs). -/
def div (x y : SoftF64) : SoftF64 :=
  let (sx, ex, mx) := unpackFin x.bits
  let (sy, ey, my) := unpackFin y.bits
  let s := sx ^^^ sy
  let (mxN, shx) := norm64 mx
  let (myN, shy) := norm64 my
  let xu := mxN >>> (11 : UInt64)
  let yu := myN >>> (11 : UInt64)
  let lt := ultMask64 xu yu
  let xu' := ctSelect64 lt (xu <<< (1 : UInt64)) xu
  let eAdj := lt &&& (1 : UInt64)
  let (q, rem) := divLoop yu 54 (0 : UInt64) xu'
  let m55 := (q <<< (1 : UInt64)) ||| nzBit64 rem
  let e55 := (ex - shx) - (ey - shy) - eAdj - (54 : UInt64)
  let finRes := packF64 s e55 m55
  let yNz := nzMask64 my
  let divZeroRes := ctSelect64 (nzMask64 mx)
    ((s <<< (63 : UInt64)) ||| (0x7FF0000000000000 : UInt64)) (0x7FF8000000000000 : UInt64)
  ⟨ctSelect64 yNz finRes.bits divZeroRes⟩

/-- Fixed 54-step branchless digit-by-digit square-root loop (`rem` counts down from 54 to 0). -/
def sqrtLoop (xu : UInt64) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, m, r => (m, r)
  | rem + 1, m, r =>
    let pair : UInt64 :=
      if rem ≥ 27 then (xu >>> (2 * (rem - 27)).toUInt64) &&& (3 : UInt64) else (0 : UInt64)
    let r' := (r <<< (2 : UInt64)) ||| pair
    let t := (m <<< (2 : UInt64)) + (1 : UInt64)
    let ge := ~~~(ultMask64 r' t)
    let m' := (m <<< (1 : UInt64)) ||| (ge &&& (1 : UInt64))
    let rNext := ctSelect64 ge (r' - t) r'
    sqrtLoop xu rem m' rNext

/-- Branchless IEEE-754 binary64 square root (exact RNE for all non-negative finite inputs;
    returns `-0.0` for `-0.0`, quiet NaN for negative non-zero inputs). -/
def sqrt (x : SoftF64) : SoftF64 :=
  let (sx, ex, mx) := unpackFin x.bits
  let (mxN, shx) := norm64 mx
  let xu := mxN >>> (11 : UInt64)
  let expE := ex - shx + (63 : UInt64)
  let oddBit := expE &&& (1 : UInt64)
  let oddMask := (0 : UInt64) - oddBit
  let xu' := ctSelect64 oddMask (xu <<< (1 : UInt64)) xu
  let expEven := expE - oddBit
  let expHalf := sar64 expEven (1 : UInt64)
  let (root, rem) := sqrtLoop xu' 54 (0 : UInt64) (0 : UInt64)
  let m55 := (root <<< (1 : UInt64)) ||| nzBit64 rem
  let finRes := packF64 sx (expHalf - (54 : UInt64)) m55
  let negNz := ((0 : UInt64) - sx) &&& nzMask64 mx
  ⟨ctSelect64 negNz (0x7FF8000000000000 : UInt64) finRes.bits⟩

/-- Map finite binary64 bit pattern to monotonic signed `Int64` order key (`-0.0` and `+0.0` both → `0`). -/
@[inline] def toOrderedKey (u : UInt64) : UInt64 :=
  let sm := sgnMask64 u
  let mag := u &&& (0x7FFFFFFFFFFFFFFF : UInt64)
  ctSelect64 sm ((0 : UInt64) - mag) mag

/-- Branchless less-than mask (`0xFFFFFFFFFFFFFFFF` iff `x < y` on finite binary64). -/
@[inline] def ltMask (x y : SoftF64) : UInt64 :=
  sltMask64 (toOrderedKey x.bits) (toOrderedKey y.bits)

/-- Constant-time strict comparison `x < y` on finite binary64 values. -/
@[inline] def lt (x y : SoftF64) : Bool :=
  (ltMask x y &&& (1 : UInt64)) == (1 : UInt64)

/-! ## Integer ↔ Binary64 Conversions (Branchless) -/

/-- Exact branchless conversion of signed `Int64` to IEEE-754 binary64 (RNE). -/
@[inline] def ofInt64 (i : Int64) : SoftF64 :=
  let u := i.toUInt64
  let s := u >>> (63 : UInt64)
  let sm := sgnMask64 u
  let mag := ctSelect64 sm ((0 : UInt64) - u) u
  let (mNorm, sh) := norm64 mag
  let m55 := shrSticky mNorm (9 : UInt64)
  packF64 s ((9 : UInt64) - sh) m55

/-- Exact branchless conversion of signed `Int32` to IEEE-754 binary64. -/
@[inline] def ofInt32 (i : Int32) : SoftF64 :=
  ofInt64 i.toInt64

/-- Branchless `floor(x)` to signed `Int64` (exact for finite `|x| < 2^62`). -/
@[inline] def floorInt64 (x : SoftF64) : Int64 :=
  let (s, e, m) := unpackFin x.bits
  let eNeg := sgnMask64 e
  let shL := e &&& (~~~eNeg)
  let d := ((0 : UInt64) - e) &&& eNeg
  let lt64 := ultMask64 d (64 : UInt64)
  let dc := d &&& (63 : UInt64)
  let qNeg := (m >>> dc) &&& lt64
  let remMask := ctSelect64 lt64 (((1 : UInt64) <<< dc) - (1 : UInt64)) 0xFFFFFFFFFFFFFFFF
  let fracNz := nzBit64 (m &&& remMask)
  let q := ctSelect64 eNeg qNeg (m <<< (shL &&& (63 : UInt64)))
  let fNz := fracNz &&& (eNeg &&& (1 : UInt64))
  let sm := (0 : UInt64) - s
  let res := ctSelect64 sm ((0 : UInt64) - (q + fNz)) q
  res.toInt64

/-- Branchless truncation toward zero to signed `Int64` (exact for finite `|x| < 2^62`). -/
@[inline] def truncInt64 (x : SoftF64) : Int64 :=
  let (s, e, m) := unpackFin x.bits
  let eNeg := sgnMask64 e
  let shL := e &&& (~~~eNeg)
  let d := ((0 : UInt64) - e) &&& eNeg
  let lt64 := ultMask64 d (64 : UInt64)
  let qNeg := (m >>> (d &&& (63 : UInt64))) &&& lt64
  let q := ctSelect64 eNeg qNeg (m <<< (shL &&& (63 : UInt64)))
  let sm := (0 : UInt64) - s
  let res := ctSelect64 sm ((0 : UInt64) - q) q
  res.toInt64

/-- Branchless truncation toward zero to unsigned `UInt64` (exact for finite `0 ≤ x < 2^64`). -/
@[inline] def truncUInt64 (x : SoftF64) : UInt64 :=
  let (s, e, m) := unpackFin x.bits
  let eNeg := sgnMask64 e
  let shL := e &&& (~~~eNeg)
  let d := ((0 : UInt64) - e) &&& eNeg
  let lt64 := ultMask64 d (64 : UInt64)
  let qNeg := (m >>> (d &&& (63 : UInt64))) &&& lt64
  let q := ctSelect64 eNeg qNeg (m <<< (shL &&& (63 : UInt64)))
  let nonNeg := ~~~((0 : UInt64) - s)
  q &&& nonNeg

/-- Branchless round-to-nearest-even integer `rint(x)` to signed `Int64`
    (exact for finite `|x| < 2^62`). -/
@[inline] def rintInt64 (x : SoftF64) : Int64 :=
  let (s, e, m) := unpackFin x.bits
  let eNeg := sgnMask64 e
  let shL := e &&& (~~~eNeg)
  let d := ((0 : UInt64) - e) &&& eNeg
  let mSh := shrSticky (m <<< (2 : UInt64)) d
  let q2 : UInt64 := mSh >>> (2 : UInt64)
  let inc : UInt64 := ((mSh &&& (3 : UInt64)) + (q2 &&& (1 : UInt64)) + (1 : UInt64)) >>> (2 : UInt64)
  let qNeg : UInt64 := q2 + inc
  let q := ctSelect64 eNeg qNeg (m <<< (shL &&& (63 : UInt64)))
  let sm := (0 : UInt64) - s
  let res := ctSelect64 sm ((0 : UInt64) - q) q
  res.toInt64

/-! ## Falcon Constant-Time `fprExpmP63` (`⌊2^63 · ccs · exp(-d)⌋`) -/

/-- Degree-12 Chebyshev-minimax coefficients for `2^63 · exp(-d)` on `[0, ln 2]`
    (stored from `d^12` down to `d^0`; max error ≤ 2 ULPs out of `2^63`, i.e. `< 2^-62`). -/
def expmC0  : UInt64 := 0x000000032d4c198c
def expmC1  : UInt64 := 0x000000335976b94a
def expmC2  : UInt64 := 0x0000024d0828c056
def expmC3  : UInt64 := 0x0000171bdce4f359
def expmC4  : UInt64 := 0x0000d00bfde063af
def expmC5  : UInt64 := 0x00068067ad7abd9c
def expmC6  : UInt64 := 0x002d82d81885a853
def expmC7  : UInt64 := 0x011111110dbf1a21
def expmC8  : UInt64 := 0x0555555554fef456
def expmC9  : UInt64 := 0x1555555555501b05
def expmC10 : UInt64 := 0x3fffffffffffd5e5
def expmC11 : UInt64 := 0x7fffffffffffff7b
def expmC12 : UInt64 := 0x7fffffffffffffff

/-- Branchless Falcon `fpr_expm_p63(d, ccs)`: computes `⌊2^63 · ccs · exp(-d)⌋`
    for `d ∈ [0, ln 2)` and `ccs ∈ [0, 1]` with `< 2^-61` relative error. -/
def fprExpmP63 (d ccs : SoftF64) : UInt64 :=
  let z := truncUInt64 (mul d twoPow63)
  let y := expmC0
  let y := expmC1  - mul64Hi63 z y
  let y := expmC2  - mul64Hi63 z y
  let y := expmC3  - mul64Hi63 z y
  let y := expmC4  - mul64Hi63 z y
  let y := expmC5  - mul64Hi63 z y
  let y := expmC6  - mul64Hi63 z y
  let y := expmC7  - mul64Hi63 z y
  let y := expmC8  - mul64Hi63 z y
  let y := expmC9  - mul64Hi63 z y
  let y := expmC10 - mul64Hi63 z y
  let y := expmC11 - mul64Hi63 z y
  let y := expmC12 - mul64Hi63 z y
  let zc := truncUInt64 (mul ccs twoPow63)
  mul64Hi63 y zc

/-! ## Algebraic Properties of `SoftF64` (Zero Axioms) -/

theorem neg_neg (x : SoftF64) : neg (neg x) = x := by
  cases x with | mk b =>
  simp only [neg, SoftF64.mk.injEq]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.xor_assoc]

theorem abs_neg (x : SoftF64) : abs (neg x) = abs x := by
  cases x with | mk b =>
  simp only [abs, neg, SoftF64.mk.injEq]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases hi : i < 63
  · have h0 : (0x8000000000000000 : UInt64).toBitVec.getLsbD i = false := by
      have hbv : (0x8000000000000000 : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 63) := by decide
      rw [hbv, BitVec.getLsbD_ofNat]
      simp only [hi64, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (2 ^ 63 : Nat) / 2 ^ i % 2 = 0 := by
        have hpow : (2 : Nat) ^ 63 = 2 ^ i * 2 ^ (63 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
        rw [hpow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
        have hsub : 63 - i = (62 - i) + 1 := by omega
        rw [hsub, Nat.pow_succ]; omega
      simp [hdiv]
    rw [h0, Bool.xor_false]
  · have heq : i = 63 := by omega
    subst heq
    have h0 : (0x7FFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD 63 = false := by decide
    rw [h0, Bool.and_false, Bool.and_false]

theorem abs_idem (x : SoftF64) : abs (abs x) = abs x := by
  cases x with | mk b =>
  simp only [abs, SoftF64.mk.injEq]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.and_assoc]

theorem sub_eq_add_neg (x y : SoftF64) : sub x y = add x (neg y) := rfl

private theorem ctSelect64_zero (a b : UInt64) : ctSelect64 0 a b = b := by
  unfold ctSelect64
  apply UInt64.eq_of_toBitVec_eq
  simp

private theorem ctSelect64_allOnes (a b : UInt64) : ctSelect64 0xFFFFFFFFFFFFFFFF a b = a := by
  unfold ctSelect64
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD i = true := by
    have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
    rw [hall, BitVec.getLsbD_allOnes]; simp [hi]
  rw [h1, Bool.true_and]
  cases b.toBitVec.getLsbD i <;> cases a.toBitVec.getLsbD i <;> rfl

private theorem sgnMask64_eq (x : UInt64) :
    sgnMask64 x = if x.toNat ≥ 2 ^ 63 then 0xFFFFFFFFFFFFFFFF else 0 := by
  unfold sgnMask64
  have hlt := x.toNat_lt
  have hsh : (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := rfl
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases h : x.toNat ≥ 2 ^ 63
  · rw [ite_eq_left h]
    apply UInt64.toNat_inj.mp
    have hq : x.toNat / 2 ^ 63 = 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact h) hlt
    rw [UInt64.toNat_sub, hsh, hq]; decide
  · rw [ite_eq_right h]
    apply UInt64.toNat_inj.mp
    have hq : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge h)
    rw [UInt64.toNat_sub, hsh, hq]; decide

private theorem nzMask64_eq (x : UInt64) :
    nzMask64 x = if x = 0 then 0 else 0xFFFFFFFFFFFFFFFF := by
  unfold nzMask64
  rw [sgnMask64_eq]
  by_cases h : x = 0
  · subst h; simp
  · rw [ite_eq_right h]
    have hx_pos : 0 < x.toNat := by
      cases Nat.eq_zero_or_pos x.toNat with
      | inl h0 => exact absurd (UInt64.toNat_inj.mp h0) h
      | inr hp => exact hp
    have hlt := x.toNat_lt
    have hsub : ((0 : UInt64) - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub]
      simp only [UInt64.toNat_zero, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have hor : (x ||| ((0 : UInt64) - x)).toNat ≥ 2 ^ 63 := by
      rw [UInt64.toNat_or, hsub]
      by_cases hx_hi : x.toNat ≥ 2 ^ 63
      · exact Nat.le_trans hx_hi Nat.left_le_or
      · have hneg_hi : 2 ^ 64 - x.toNat ≥ 2 ^ 63 := by omega
        exact Nat.le_trans hneg_hi Nat.right_le_or
    rw [ite_eq_left hor]

private theorem bv_getLsbD_63 (w : BitVec 64) :
    w.getLsbD 63 = decide (2 ^ 63 ≤ w.toNat) := by
  have hw := w.isLt
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
  by_cases hge : 2 ^ 63 ≤ w.toNat
  · have hdiv : w.toNat / 2 ^ 63 = 1 := Nat.div_eq_of_lt_le (by omega) hw
    simp [hge, hdiv]
  · have hdiv : w.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)
    simp [hge, hdiv]

private theorem ultMask64_eq (a b : UInt64) :
    ultMask64 a b = if a.toNat < b.toNat then 0xFFFFFFFFFFFFFFFF else 0 := by
  unfold ultMask64
  rw [sgnMask64_eq]
  have hbit : (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))).toBitVec.getLsbD 63 =
      decide (a.toNat < b.toNat) := by
    have hmsb : ∀ (u v : BitVec 64),
        (((~~~u) &&& v) ||| ((~~~(u ^^^ v)) &&& (u - v))).getLsbD 63 =
          decide (u.toNat < v.toNat) := by
      intro u v
      have hu := u.isLt
      have hv := v.isLt
      rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_not, BitVec.getLsbD_not, BitVec.getLsbD_xor,
          bv_getLsbD_63 u, bv_getLsbD_63 v, bv_getLsbD_63 (u - v), BitVec.toNat_sub]
      by_cases h1 : 2 ^ 63 ≤ u.toNat <;> by_cases h2 : 2 ^ 63 ≤ v.toNat
      · by_cases hlt : u.toNat < v.toNat
        · have hsub : (2 ^ 64 - v.toNat + u.toNat) % 2 ^ 64 = 2 ^ 64 + u.toNat - v.toNat := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hsub]
          have hge : 2 ^ 63 ≤ 2 ^ 64 + u.toNat - v.toNat := by omega
          simp [h1, h2, hlt, hge]
        · have hsub : (2 ^ 64 - v.toNat + u.toNat) % 2 ^ 64 = u.toNat - v.toNat := by
            have : 2 ^ 64 - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have hng : ¬ 2 ^ 63 ≤ u.toNat - v.toNat := by omega
          simp [h1, h2, hlt, hng]
      · have hng : ¬ u.toNat < v.toNat := by omega
        simp [h1, h2, hng]
      · have hlt : u.toNat < v.toNat := by omega
        simp [h1, h2, hlt]
      · by_cases hlt : u.toNat < v.toNat
        · have hsub : (2 ^ 64 - v.toNat + u.toNat) % 2 ^ 64 = 2 ^ 64 + u.toNat - v.toNat := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hsub]
          have hge : 2 ^ 63 ≤ 2 ^ 64 + u.toNat - v.toNat := by omega
          simp [h1, h2, hlt, hge]
        · have hsub : (2 ^ 64 - v.toNat + u.toNat) % 2 ^ 64 = u.toNat - v.toNat := by
            have : 2 ^ 64 - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have hng : ¬ 2 ^ 63 ≤ u.toNat - v.toNat := by omega
          simp [h1, h2, hlt, hng]
    simpa [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
           UInt64.toBitVec_xor, UInt64.toBitVec_sub] using hmsb a.toBitVec b.toBitVec
  have hge_iff : ((((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))).toNat ≥ 2 ^ 63) ↔
      a.toNat < b.toNat := by
    have h63 := bv_getLsbD_63 (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))).toBitVec
    rw [hbit] at h63
    have htn : (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))).toBitVec.toNat =
        (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))).toNat := rfl
    rw [htn] at h63
    constructor
    · intro hge
      have ht : decide (a.toNat < b.toNat) = true := by rw [h63]; exact decide_eq_true hge
      exact of_decide_eq_true ht
    · intro hlt
      have ht : decide (2 ^ 63 ≤ (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))).toNat) = true := by
        rw [← h63]; exact decide_eq_true hlt
      exact of_decide_eq_true ht
  by_cases hlt : a.toNat < b.toNat
  · rw [ite_eq_left (hge_iff.mpr hlt), ite_eq_left hlt]
  · rw [ite_eq_right (fun h => hlt (hge_iff.mp h)), ite_eq_right hlt]

private theorem add_swap_symm (x y : UInt64) :
    let xa := x &&& (0x7FFFFFFFFFFFFFFF : UInt64)
    let ya := y &&& (0x7FFFFFFFFFFFFFFF : UInt64)
    let sw1 := ultMask64 xa ya ||| ((~~~(nzMask64 (xa ^^^ ya))) &&& ultMask64 y x)
    let sw2 := ultMask64 ya xa ||| ((~~~(nzMask64 (ya ^^^ xa))) &&& ultMask64 x y)
    (ctSelect64 sw1 y x, ctSelect64 sw1 x y) = (ctSelect64 sw2 x y, ctSelect64 sw2 y x) := by
  intro xa ya sw1 sw2
  have hsw1 : sw1 = (if xa.toNat < ya.toNat then 0xFFFFFFFFFFFFFFFF else 0) |||
      ((~~~(if xa ^^^ ya = 0 then 0 else 0xFFFFFFFFFFFFFFFF)) &&&
       (if y.toNat < x.toNat then 0xFFFFFFFFFFFFFFFF else 0)) := by
    simp only [sw1, ultMask64_eq, nzMask64_eq]
  have hsw2 : sw2 = (if ya.toNat < xa.toNat then 0xFFFFFFFFFFFFFFFF else 0) |||
      ((~~~(if ya ^^^ xa = 0 then 0 else 0xFFFFFFFFFFFFFFFF)) &&&
       (if x.toNat < y.toNat then 0xFFFFFFFFFFFFFFFF else 0)) := by
    simp only [sw2, ultMask64_eq, nzMask64_eq]
  have horAll : ∀ w : UInt64, (0xFFFFFFFFFFFFFFFF : UInt64) ||| w = 0xFFFFFFFFFFFFFFFF := by
    intro w; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD i = true := by
      have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
      rw [hall, BitVec.getLsbD_allOnes]; simp [hi]
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, h1, Bool.true_or]
  have horZero : ∀ w : UInt64, (0 : UInt64) ||| ((~~~(0xFFFFFFFFFFFFFFFF : UInt64)) &&& w) = 0 := by
    intro w; apply UInt64.eq_of_toBitVec_eq
    have h0 : (~~~(0xFFFFFFFFFFFFFFFF : UInt64)).toBitVec = 0 := by decide
    rw [UInt64.toBitVec_or, UInt64.toBitVec_and, h0]
    simp
  have hxor_eq_zero : ∀ u v : UInt64, u ^^^ v = 0 → u = v := by
    intro u v h0
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbv : (u.toBitVec ^^^ v.toBitVec).getLsbD i = false := by
      have h1 : u.toBitVec ^^^ v.toBitVec = 0 := by
        simpa [UInt64.toBitVec_xor] using congrArg UInt64.toBitVec h0
      rw [h1]; simp
    rw [BitVec.getLsbD_xor] at hbv
    cases hu : u.toBitVec.getLsbD i <;> cases hv : v.toBitVec.getLsbD i <;> simp_all
  by_cases hlt1 : xa.toNat < ya.toNat
  · have hlt2 : ¬ ya.toNat < xa.toNat := by omega
    have hne : ya ^^^ xa ≠ 0 := fun h0 => by
      have heq : ya = xa := hxor_eq_zero ya xa h0
      rw [heq] at hlt1; exact Nat.lt_irrefl _ hlt1
    have e1 : sw1 = 0xFFFFFFFFFFFFFFFF := by rw [hsw1, ite_eq_left hlt1, horAll]
    have e2 : sw2 = 0 := by rw [hsw2, ite_eq_right hlt2, ite_eq_right hne, horZero]
    simp only [e1, e2, ctSelect64_allOnes, ctSelect64_zero]
  · by_cases hlt2 : ya.toNat < xa.toNat
    · have hne : xa ^^^ ya ≠ 0 := fun h0 => by
        have heq : xa = ya := hxor_eq_zero xa ya h0
        rw [heq] at hlt2; exact Nat.lt_irrefl _ hlt2
      have e1 : sw1 = 0 := by rw [hsw1, ite_eq_right hlt1, ite_eq_right hne, horZero]
      have e2 : sw2 = 0xFFFFFFFFFFFFFFFF := by rw [hsw2, ite_eq_left hlt2, horAll]
      simp only [e1, e2, ctSelect64_allOnes, ctSelect64_zero]
    · have heq : xa = ya := UInt64.toNat_inj.mp (by omega)
      have hx1 : xa ^^^ ya = 0 := by rw [heq]; apply UInt64.eq_of_toBitVec_eq; simp
      have hx2 : ya ^^^ xa = 0 := by rw [heq]; apply UInt64.eq_of_toBitVec_eq; simp
      by_cases hxy : y.toNat < x.toNat
      · have hyx : ¬ x.toNat < y.toNat := by omega
        have e1 : sw1 = 0xFFFFFFFFFFFFFFFF := by
          rw [hsw1, ite_eq_right hlt1, ite_eq_left hx1, ite_eq_left hxy]; decide
        have e2 : sw2 = 0 := by
          rw [hsw2, ite_eq_right hlt2, ite_eq_left hx2, ite_eq_right hyx]; decide
        simp only [e1, e2, ctSelect64_allOnes, ctSelect64_zero]
      · by_cases hyx : x.toNat < y.toNat
        · have e1 : sw1 = 0 := by
            rw [hsw1, ite_eq_right hlt1, ite_eq_left hx1, ite_eq_right hxy]; decide
          have e2 : sw2 = 0xFFFFFFFFFFFFFFFF := by
            rw [hsw2, ite_eq_right hlt2, ite_eq_left hx2, ite_eq_left hyx]; decide
          simp only [e1, e2, ctSelect64_allOnes, ctSelect64_zero]
        · have hbe : x = y := UInt64.toNat_inj.mp (by omega)
          subst hbe; rfl

/-- Exact bit-level commutativity of `SoftF64.add` across all `2^128` inputs. -/
theorem add_comm (x y : SoftF64) : add x y = add y x := by
  unfold add
  dsimp only
  have hpair := add_swap_symm x.bits y.bits
  dsimp only at hpair
  exact congrArg (fun p : UInt64 × UInt64 =>
    let (sx, ex, mx) := unpackFin p.1
    let (sy, ey, my) := unpackFin p.2
    let d := ex - ey
    let mx3 := mx <<< (3 : UInt64)
    let myAl := shrSticky (my <<< (3 : UInt64)) d
    let sameSign := ~~~(nzMask64 (sx ^^^ sy))
    let sum := ctSelect64 sameSign (mx3 + myAl) (mx3 - myAl)
    let (mNorm, sh) := norm64 sum
    let m55 := shrSticky mNorm (9 : UInt64)
    packF64 sx (ex + (6 : UInt64) - sh) m55) hpair

/-- Exact bit-level commutativity of `SoftF64.mul` across all `2^128` inputs. -/
theorem mul_comm (x y : SoftF64) : mul x y = mul y x := by
  unfold mul
  dsimp only
  have hmul := mul64_comm (norm64 (unpackFin x.bits).2.2).1 (norm64 (unpackFin y.bits).2.2).1
  rw [hmul]
  have hs : (unpackFin x.bits).1 ^^^ (unpackFin y.bits).1 =
            (unpackFin y.bits).1 ^^^ (unpackFin x.bits).1 := by
    apply UInt64.eq_of_toBitVec_eq; simp [BitVec.xor_comm]
  have he : ∀ (ex ey shx shy eAdj : UInt64),
      ex + ey - shx - shy + eAdj = ey + ex - shy - shx + eAdj := by
    intro ex ey shx shy eAdj
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
    bv_omega
  rw [hs, he]

/-! ## Build-Time `#guard` Corner-Case Checks -/

#guard ofInt64 0 == zero
#guard ofInt64 1 == one
#guard ofInt64 (-1) == negOne
#guard ofInt64 12289 == ofBits 0x40c8008000000000
#guard ofInt64 (-9223372036854775808) == ofBits 0xc3e0000000000000
#guard add one one == two
#guard add one negOne == zero
#guard add negOne one == zero
#guard add negZero zero == zero
#guard add negZero negZero == negZero
-- Exact IEEE-754 tie-to-even: 1.0 + 2^-53 = 1.0 (even LSB), (1 + 2^-52) + 2^-53 = 1 + 2^-51 (odd LSB)
#guard add one (ofBits 0x3ca0000000000000) == one
#guard add (ofBits 0x3ff0000000000001) (ofBits 0x3ca0000000000000) == ofBits 0x3ff0000000000002
-- Exact subnormal addition & carry into smallest normal
#guard add (ofBits 0x0000000000000001) (ofBits 0x0000000000000001) == ofBits 0x0000000000000002
#guard add (ofBits 0x000fffffffffffff) (ofBits 0x0000000000000001) == ofBits 0x0010000000000000
-- Exact division, square root, floor, rint, and fprExpmP63
#guard div one (ofInt64 3) == ofBits 0x3fd5555555555555
#guard div one (ofInt64 12289) == invQ
#guard sqrt two == ofBits 0x3ff6a09e667f3bcd
#guard sqrt (ofInt64 4) == two
#guard sqrt negZero == negZero
#guard floorInt64 (ofBits 0xbff8000000000000) == (-2 : Int64)
#guard floorInt64 (ofBits 0x3ff8000000000000) == (1 : Int64)
#guard rintInt64 (ofBits 0x3fe0000000000000) == (0 : Int64)
#guard rintInt64 (ofBits 0x3ff8000000000000) == (2 : Int64)
#guard rintInt64 (ofBits 0xbff8000000000000) == (-2 : Int64)
#guard fprExpmP63 zero one == 0x7fffffffffffffff
-- exp(-ln2) = 0.5 -> 2^62 = 0x4000000000000000 (within binary64 precision of ln2, < 2^-53)
#guard let v := fprExpmP63 ln2 one; v ≥ 0x3ffffffffffffe00 && v ≤ 0x4000000000000200
-- exact exp(-0.5) * 2^63 = 0x4da2cbf1be5827f9 (d = 0.5 is exact in binary64, error ≤ 2 ULPs out of 2^63!)
#guard let v := fprExpmP63 halfC one; v ≥ 0x4da2cbf1be5827f7 && v ≤ 0x4da2cbf1be5827fb

end Cryptix.CertiFNDSA.SoftF64
