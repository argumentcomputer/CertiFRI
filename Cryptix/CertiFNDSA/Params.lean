/-
  NIST FIPS 206 (FN-DSA / Falcon) parameter sets, exact key/signature sizes,
  binary64 constants (stored as pure `UInt64` bit patterns — zero hardware FP),
  and branchless constant-time `UInt64`/`UInt32` primitives.

  Covers:
  - `falcon512` (`logn = 9, n = 512, q = 12289, pk = 897 B, sigMax = 666 B`)
  - `falcon1024` (`logn = 10, n = 1024, q = 12289, pk = 1793 B, sigMax = 1280 B`)
  - `fndsa16` (`logn = 4, n = 16, q = 12289, pk = 29 B, sigMax = 73 B`) for fast `#guard` tests.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiFNDSA

/-! ## Global FIPS 206 / Falcon Ring & Arithmetic Constants -/

/-- Prime modulus `q = 12289 = 3 * 2^12 + 1`. -/
def q : Nat := 12289
def qU32 : UInt32 := 12289
def qU64 : UInt64 := 12289

/-- Half modulus `(q - 1) / 2 = 6144` for centered representation `[-6144, 6144]`. -/
def qHalf : Nat := 6144
def qHalfU32 : UInt32 := 6144

/-- Rejection threshold `5 * q = 61445` for `HashToPoint` over 16-bit samples. -/
def hashRejBound : Nat := 61445

/-- Barrett reduction constants for `q = 12289`:
    `2^28 = 268435456`, `m = ⌊2^28 / 12289⌋ = 21843`.
    Exact for all `a < 2^28` (covers `12288 * 12288 = 150994944`). -/
def barrettShift : UInt64 := 28
def barrettM : UInt64 := 21843

/-- Primitive 2048th root of unity modulo `12289`: `ψ = 7` (`7^1024 ≡ -1 mod 12289`). -/
def psi2048 : Nat := 7

/-- Nonce byte length in Falcon / FIPS 206 signatures (`r ∈ {0, 1}^{320}`). -/
def nonceSize : Nat := 40

/-- Maximum absolute magnitude of a compressed `s2` coefficient (`[-2047, 2047]`). -/
def compMaxAbs : Nat := 2047

/-! ## Parameter Set Definitions -/

/-- NIST FIPS 206 / Falcon parameter set. -/
structure Params where
  logn : Nat
  n : Nat
  /-- Squared Euclidean norm bound `β² = ⌊(1.1 * σ * √(2n))²⌋`. -/
  betaSq : Nat
  /-- Public key byte length `1 + 14 * n / 8`. -/
  pkSize : Nat
  /-- Fixed padded signature byte length `1 + 40 + compLen`. -/
  sigMax : Nat
  /-- IEEE-754 binary64 bit pattern for Gaussian standard deviation `σ`. -/
  sigmaBits : UInt64
  /-- IEEE-754 binary64 bit pattern for minimum leaf standard deviation `σ_min`. -/
  sigmaMinBits : UInt64
  deriving BEq, DecidableEq, Inhabited

namespace Params

/-- Compressed `s2` payload length in bytes (`sigMax - 41`). -/
@[inline] def compLen (p : Params) : Nat := p.sigMax - (1 + nonceSize)

/-- Public key header byte (`0x00 + logn`). -/
@[inline] def headerPk (p : Params) : UInt8 := p.logn.toUInt8

/-- Padded signature header byte (`0x30 + logn`). -/
@[inline] def headerSig (p : Params) : UInt8 := (0x30 + p.logn).toUInt8

end Params

/-- Small test parameter set (`logn = 4, n = 16, q = 12289`) for fast build-time `#guard` verification.
    `σ = 148.0`, `σ_min = 1.141085430833804`, `β² = ⌊(1.1 * 148.0 * √32)²⌋ = 848122`. -/
def fndsa16 : Params :=
  { logn         := 4
    n            := 16
    betaSq       := 848122
    pkSize       := 29
    sigMax       := 73
    sigmaBits    := 0x4062800000000000
    sigmaMinBits := 0x3ff241e2cbf5f8de }

/-- NIST FIPS 206 / Falcon-512 (NIST Category 1):
    `logn = 9, n = 512, q = 12289, σ = 165.7366171829776, β² = 34034726, pk = 897 B, sigMax = 666 B`. -/
def falcon512 : Params :=
  { logn         := 9
    n            := 512
    betaSq       := 34034726
    pkSize       := 897
    sigMax       := 666
    sigmaBits    := 0x4064b7925e32d1ef
    sigmaMinBits := 0x3ff47201bf1f7a75 }

/-- NIST FIPS 206 / Falcon-1024 (NIST Category 5):
    `logn = 10, n = 1024, q = 12289, σ = 168.38857144654395, β² = 70265242, pk = 1793 B, sigMax = 1280 B`. -/
def falcon1024 : Params :=
  { logn         := 10
    n            := 1024
    betaSq       := 70265242
    pkSize       := 1793
    sigMax       := 1280
    sigmaBits    := 0x40650c6f2d62e21a
    sigmaMinBits := 0x3ff4c5c19990c764 }

theorem fndsa16_params :
    fndsa16.n = 2 ^ fndsa16.logn ∧
    fndsa16.pkSize = 1 + 14 * fndsa16.n / 8 ∧
    fndsa16.pkSize = 29 ∧
    fndsa16.sigMax = 73 ∧
    fndsa16.compLen = 32 ∧
    fndsa16.betaSq = 848122 := by
  decide

theorem falcon512_params :
    falcon512.n = 2 ^ falcon512.logn ∧
    falcon512.pkSize = 1 + 14 * falcon512.n / 8 ∧
    falcon512.pkSize = 897 ∧
    falcon512.sigMax = 666 ∧
    falcon512.compLen = 625 ∧
    falcon512.betaSq = 34034726 := by
  decide

theorem falcon1024_params :
    falcon1024.n = 2 ^ falcon1024.logn ∧
    falcon1024.pkSize = 1 + 14 * falcon1024.n / 8 ∧
    falcon1024.pkSize = 1793 ∧
    falcon1024.sigMax = 1280 ∧
    falcon1024.compLen = 1239 ∧
    falcon1024.betaSq = 70265242 := by
  decide

/-! ## Branchless Constant-Time `UInt64` Primitives -/

/-- Broadcast bit 63 (sign bit) to all 64 bits: `0xFFFFFFFFFFFFFFFF` if bit 63 is 1, else `0`. -/
@[inline] def sgnMask64 (x : UInt64) : UInt64 :=
  (0 : UInt64) - (x >>> 63)

/-- Non-zero mask: `0xFFFFFFFFFFFFFFFF` iff `x ≠ 0`, else `0`. Branchless. -/
@[inline] def nzMask64 (x : UInt64) : UInt64 :=
  sgnMask64 (x ||| ((0 : UInt64) - x))

/-- Non-zero bit: `1` iff `x ≠ 0`, else `0`. Branchless. -/
@[inline] def nzBit64 (x : UInt64) : UInt64 :=
  (x ||| ((0 : UInt64) - x)) >>> 63

/-- Constant-time 64-bit select: returns `a` when `mask = 0xFFFFFFFFFFFFFFFF`, `b` when `mask = 0`. -/
@[inline] def ctSelect64 (mask a b : UInt64) : UInt64 :=
  b ^^^ (mask &&& (a ^^^ b))

/-- Branchless unsigned less-than mask: `0xFFFFFFFFFFFFFFFF` iff `a < b` (unsigned), else `0`. -/
@[inline] def ultMask64 (a b : UInt64) : UInt64 :=
  sgnMask64 (((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b)))

/-- Branchless signed less-than mask on two's-complement `UInt64`:
    `0xFFFFFFFFFFFFFFFF` iff `a < b` (signed 64-bit), else `0`. -/
@[inline] def sltMask64 (a b : UInt64) : UInt64 :=
  ultMask64 (a ^^^ 0x8000000000000000) (b ^^^ 0x8000000000000000)

/-- Branchless arithmetic right shift of two's-complement `x` by `k` (`k < 64`). -/
@[inline] def sar64 (x k : UInt64) : UInt64 :=
  let s := sgnMask64 x
  (x >>> k) ||| (s &&& (~~~((0xFFFFFFFFFFFFFFFF : UInt64) >>> k)))

end Cryptix.CertiFNDSA
