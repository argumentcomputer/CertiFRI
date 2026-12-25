/-
  NIST FIPS 204 (ML-DSA) parameter sets, exact key/signature sizes, and
  branchless constant-time helpers.

  Covers `ML-DSA-65` (Category 3) and `ML-DSA-87` (Category 5).
  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLDSA

/-! ## Global FIPS 204 Ring & Arithmetic Constants -/

/-- Prime modulus `q = 8380417 = 2^23 - 2^13 + 1`. -/
def q : Nat := 8380417
def qU32 : UInt32 := 8380417
def qU64 : UInt64 := 8380417

/-- Polynomial degree `n = 256` (`ℤ_q[X] / (X^256 + 1)`). -/
def n : Nat := 256

/-- Dropped bits in `Power2Round`: `d = 13` (`2^d = 8192`, `2^{d-1} = 4096`). -/
def dBits : Nat := 13
def twoD : Nat := 8192
def halfTwoD : Nat := 4096

/-- Primitive 512th root of unity modulo `8380417`: `ζ = 1753`. -/
def zeta : Nat := 1753

/-- Inverse of `256` modulo `8380417`: `256 * 8347681 ≡ 1 (mod q)`. -/
def inv256 : Nat := 8347681

/-- Montgomery constant `-q^{-1} mod 2^32 = 4236238847`. -/
def qinvNeg : UInt32 := 4236238847
/-- `R mod q = 2^32 mod 8380417 = 4193792`. -/
def montR : UInt32 := 4193792
/-- `R^2 mod q = 2^64 mod 8380417 = 2365951`. -/
def montR2 : UInt32 := 2365951
/-- `256^{-1} * R mod q = 16382`. -/
def inv256Mont : UInt32 := 16382

/-- Low-order rounding range for both `ML-DSA-65` and `ML-DSA-87`: `γ2 = (q-1)/32 = 261888`. -/
def gamma2Val : Nat := 261888
def twoGamma2Val : Nat := 523776
def mVal : Nat := 16

/-- Barrett multiplier `⌊2^32 / (2 * γ2)⌋ = 8200` (exact after 1 branchless adjust for `r < q`). -/
def g2BarrettM : UInt64 := 8200

/-! ## Parameter Set Definitions -/

/-- FIPS 204 ML-DSA parameter set. -/
structure Params where
  k : Nat
  l : Nat
  eta : Nat
  tau : Nat
  beta : Nat
  gamma1 : Nat
  gamma2 : Nat
  omega : Nat
  lambda : Nat
  /-- `bitlen(2 * eta)`: `4` for `eta = 4`, `3` for `eta = 2`. -/
  etaBits : Nat
  /-- `bitlen(2 * gamma1 - 1)`: `20` for `gamma1 = 2^19`. -/
  gamma1Bits : Nat
  deriving BEq, DecidableEq, Inhabited

namespace Params

/-- Challenge hash `c̃` byte length (`λ / 4`). -/
@[inline] def cTildeSize (p : Params) : Nat := p.lambda / 4
/-- Encoded size of one `t1` polynomial (`32 * 10 = 320`). -/
@[inline] def polyT1Size : Nat := 320
/-- Encoded size of one `t0` polynomial (`32 * 13 = 416`). -/
@[inline] def polyT0Size : Nat := 416
/-- Encoded size of one `w1` polynomial (`32 * 4 = 128` for `γ2 = (q-1)/32`). -/
@[inline] def polyW1Size : Nat := 128
/-- Encoded size of one `s1` or `s2` polynomial. -/
@[inline] def polyEtaSize (p : Params) : Nat := 32 * p.etaBits
/-- Encoded size of one `z` polynomial (`32 * 20 = 640`). -/
@[inline] def polyZSize (p : Params) : Nat := 32 * p.gamma1Bits
/-- Public key size in bytes (`32 + 320 * k`). -/
@[inline] def pkSize (p : Params) : Nat := 32 + p.k * polyT1Size
/-- Secret key size in bytes (`128 + (l + k) * polyEtaSize + k * 416`). -/
@[inline] def skSize (p : Params) : Nat :=
  32 + 32 + 64 + (p.l + p.k) * p.polyEtaSize + p.k * polyT0Size
/-- Signature size in bytes (`λ/4 + l * polyZSize + ω + k`). -/
@[inline] def sigSize (p : Params) : Nat :=
  p.cTildeSize + p.l * p.polyZSize + p.omega + p.k

end Params

/-- FIPS 204 Table 1: `ML-DSA-65` (NIST Category 3). -/
def mlDsa65 : Params :=
  { k := 6, l := 5, eta := 4, tau := 49, beta := 196
    gamma1 := 524288, gamma2 := 261888, omega := 55, lambda := 192
    etaBits := 4, gamma1Bits := 20 }

/-- FIPS 204 Table 1: `ML-DSA-87` (NIST Category 5). -/
def mlDsa87 : Params :=
  { k := 8, l := 7, eta := 2, tau := 60, beta := 120
    gamma1 := 524288, gamma2 := 261888, omega := 75, lambda := 256
    etaBits := 3, gamma1Bits := 20 }

theorem mlDsa65_sizes :
    mlDsa65.pkSize = 1952 ∧ mlDsa65.skSize = 4032 ∧ mlDsa65.sigSize = 3309 := by
  decide

theorem mlDsa87_sizes :
    mlDsa87.pkSize = 2592 ∧ mlDsa87.skSize = 4896 ∧ mlDsa87.sigSize = 4627 := by
  decide

/-! ## Branchless Constant-Time Helpers -/

/-- Branchless constant-time select on `UInt32`: returns `a` if `flag == 1`, `b` if `flag == 0`. -/
@[inline] def ctSelectU32 (flag a b : UInt32) : UInt32 :=
  let mask := (0 : UInt32) - (flag &&& 1)
  b ^^^ (mask &&& (a ^^^ b))

/-- Branchless `a ≥ b` returning `1` or `0` (valid when `a, b < 2^31`). -/
@[inline] def ctGeU32 (a b : UInt32) : UInt32 :=
  -- `(a - b)` has MSB `1` iff `a < b` when `a, b < 2^31`.
  ((a - b) >>> 31) ^^^ 1

/-- Branchless `a > b` returning `1` or `0` (valid when `a, b < 2^31`). -/
@[inline] def ctGtU32 (a b : UInt32) : UInt32 :=
  ((b - a) >>> 31)

/-- Branchless byte equality indicator: `1` iff `a == b`. -/
@[inline] def ctEqU8 (a b : UInt8) : UInt8 :=
  let x := a ^^^ b
  let x := x ||| (x >>> 4)
  let x := x ||| (x >>> 2)
  let x := x ||| (x >>> 1)
  (x &&& 1) ^^^ 1

/-- Branchless constant-time byte-array equality returning `Bool` (no early exit). -/
def ctEqBytes (a b : ByteArray) : Bool :=
  if a.size != b.size then false
  else
    let diff := Id.run do
      let mut acc : UInt8 := 0
      for i in [0:a.size] do
        let ba := if h : i < a.size then a[i]'h else 0
        let bb := if h : i < b.size then b[i]'h else 0
        acc := acc ||| (ba ^^^ bb)
      return acc
    ctEqU8 diff 0 == 1

/-- Convert a canonical coefficient `r ∈ [0, q-1]` to its centered absolute value `|r mod± q|`.
    Branchless. -/
@[inline] def absCenteredU32 (r : UInt32) : UInt32 :=
  -- Since `q = 8380417` is odd, `q / 2 = 4190208`. Values `> 4190208` represent `r - q < 0`.
  let isNeg := ctGtU32 r 4190208
  ctSelectU32 isNeg (qU32 - r) r

/-- Check `r ∈ [0, q-1]` has `|r mod± q| < bound` branchlessly (returns `1` if strictly within bound). -/
@[inline] def ctNormLtU32 (r bound : UInt32) : UInt32 :=
  ctGtU32 bound (absCenteredU32 r)

end Cryptix.CertiMLDSA
