/-
  NIST FIPS 206 (FN-DSA / Falcon) core signing & verification algorithms:
  - Buffered `Shake256Prng` over `Cryptix.Sha3.XofState`
  - Constant-time 72-bit `RCDT` `baseSampler`, `berExp` (via `SoftF64.fprExpmP63`),
    discrete Gaussian `samplerZ`, and recursive `ffSampling` over `SoftF64` `LdlTree`
  - NTRU basis validation (`checkNtruBasis`), public-key derivation (`publicKeyFromBasis`),
    key expansion (`expandSecretKey`), and constant-time signing (`signExpanded`, `sign`)
  - Integer-only mod-`q` NTT verification (`verify`) with zero floating-point operations
  - Proved `verify_sound_norm_bound` (strictly `[propext, Classical.choice, Quot.sound]`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.Sha3
public import Cryptix.CertiFNDSA.Params
public import Cryptix.CertiFNDSA.SoftF64
public import Cryptix.CertiFNDSA.Ntt
public import Cryptix.CertiFNDSA.Fft
public import Cryptix.CertiFNDSA.Codec

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiFNDSA.Core

open Cryptix.Sha3
open Cryptix.CertiFNDSA
open Cryptix.CertiFNDSA.SoftF64
open Cryptix.CertiFNDSA.Ntt
open Cryptix.CertiFNDSA.Fft
open Cryptix.CertiFNDSA.Codec

/-! ## 1. Deterministic Buffered `SHAKE256` CSPRNG -/

/-- Buffered incremental `SHAKE256` byte stream for deterministic signing. -/
structure Shake256Prng where
  xof : XofState
  buf : ByteArray
  pos : Nat
  deriving Inhabited

namespace Shake256Prng

/-- Initialize a `SHAKE256` CSPRNG from `seed`. -/
def init (seed : ByteArray) : Shake256Prng :=
  let (blk, xof') := (XofState.init256 seed).squeezeBlock
  { xof := xof', buf := blk, pos := 0 }

/-- Draw one byte from `prng`. -/
@[inline] def nextByte (p : Shake256Prng) : UInt8 × Shake256Prng :=
  if h : p.pos < p.buf.size then
    (p.buf[p.pos]'h, { p with pos := p.pos + 1 })
  else
    let (blk, xof') := p.xof.squeezeBlock
    let b := if h0 : 0 < blk.size then blk[0]'h0 else 0
    (b, { xof := xof', buf := blk, pos := 1 })

/-- Draw a uniform 64-bit unsigned word (8 bytes, little-endian). -/
def nextU64 (p : Shake256Prng) : UInt64 × Shake256Prng :=
  let (b0, p) := p.nextByte
  let (b1, p) := p.nextByte
  let (b2, p) := p.nextByte
  let (b3, p) := p.nextByte
  let (b4, p) := p.nextByte
  let (b5, p) := p.nextByte
  let (b6, p) := p.nextByte
  let (b7, p) := p.nextByte
  let w : UInt64 :=
    b0.toUInt64 |||
    (b1.toUInt64 <<< (8 : UInt64))  |||
    (b2.toUInt64 <<< (16 : UInt64)) |||
    (b3.toUInt64 <<< (24 : UInt64)) |||
    (b4.toUInt64 <<< (32 : UInt64)) |||
    (b5.toUInt64 <<< (40 : UInt64)) |||
    (b6.toUInt64 <<< (48 : UInt64)) |||
    (b7.toUInt64 <<< (56 : UInt64))
  (w, p)

/-- Draw a uniform 72-bit unsigned integer as `(hi8, lo64)` (9 bytes). -/
def nextU72 (p : Shake256Prng) : (UInt64 × UInt64) × Shake256Prng :=
  let (lo, p) := p.nextU64
  let (hiB, p) := p.nextByte
  ((hiB.toUInt64, lo), p)

end Shake256Prng

/-! ## 2. Constant-Time Discrete Gaussian Sampler (`baseSampler`, `berExp`, `samplerZ`) -/

/-- Exact 72-bit Falcon reverse cumulative distribution table `RCDT[0..17]`
    for `σ_max = 1.8205` (`RCDT[k] = round(2^72 * P(z0 > k))`).
    Split into `(hi8, lo64)` pairs; top 24 bits of entry 0 = `0xa3f7f4 = 10745844`
    matching Falcon reference `sign.c`. -/
def rcdtHi : Array UInt64 := #[
  0xa3, 0x54, 0x22, 0x0a, 0x02, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
]

def rcdtLo : Array UInt64 := #[
  0xf7f42ed3ac39180a, 0xd32b181f3f7ddb8a, 0x7dcdd0934829c206,
  0xd1754377c7994aea, 0x95846caef33f1f75, 0x774ac754ed74bd64,
  0x1024dd542b776ae9, 0x01a1ffdc65ad63df, 0x001f80d88a7b642c,
  0x0001c3fdb2040c6d, 0x000012cf24d031fe, 0x000000949f8b0922,
  0x00000003665da99a, 0x000000000ebf6ebc, 0x00000000002f5d7f,
  0x0000000000007099, 0x00000000000000c6, 0x0000000000000001
]

/-- Constant-time 72-bit unsigned comparison `(aHi, aLo) < (bHi, bLo)`. -/
@[inline] def ult72Bit (aHi aLo bHi bLo : UInt64) : UInt64 :=
  let ltHi := ultMask64 aHi bHi
  let eqHi := ~~~(nzMask64 (aHi ^^^ bHi))
  let ltLo := ultMask64 aLo bLo
  (ltHi ||| (eqHi &&& ltLo)) &&& (1 : UInt64)

/-- Constant-time Falcon `BaseSampler`: samples `z0 ∈ [0, 18]` from the half-Gaussian
    `D_{ℤ^+, 0, σ_max}` by scanning all 18 entries of `RCDT` branchlessly. -/
def baseSampler (prng : Shake256Prng) : UInt64 × Shake256Prng :=
  let ((uHi, uLo), prng') := prng.nextU72
  let z0 := Id.run do
    let mut acc : UInt64 := 0
    for k in [0:18] do
      let rHi := if h : k < rcdtHi.size then rcdtHi[k]'h else 0
      let rLo := if h : k < rcdtLo.size then rcdtLo[k]'h else 0
      acc := acc + ult72Bit uHi uLo rHi rLo
    return acc
  (z0, prng')

/-- Compute the 64-bit acceptance threshold `z ≈ 2^64 · ccs · exp(-max(x, 0))` for
    constant-time `BerExp(x, ccs)`. Branchlessly clamps negative `x` (including `-0.0`
    and tiny negative jitter `-ε ∈ (-ln 2, 0)`) to `+0.0` BEFORE computing
    `s = truncInt64(x' * invLn2)` and `r = x' - s * ln2`, eliminating the `0⁻` discontinuity. -/
def berExpThreshold (x ccs : SoftF64) : UInt64 :=
  let xNeg := sgnMask64 x.bits
  let xNonNeg : SoftF64 := ofBits (ctSelect64 xNeg zero.bits x.bits)
  let tooLarge := ~~~(ltMask xNonNeg (ofInt64 64))
  let xClamped : SoftF64 := ofBits (ctSelect64 tooLarge (ofInt64 64).bits xNonNeg.bits)
  let s := truncInt64 (mul xClamped invLn2)
  let rRaw := sub xClamped (mul (ofInt64 s) ln2)
  let r : SoftF64 := ofBits (ctSelect64 (sgnMask64 rRaw.bits) zero.bits rRaw.bits)
  let sU := s.toUInt64
  let isNeg := sgnMask64 sU
  let sPos := sU &&& (~~~isNeg)
  let ge64 := (~~~(ultMask64 sPos (64 : UInt64))) ||| tooLarge
  let sClamped := ctSelect64 ge64 (63 : UInt64) sPos
  let y := fprExpmP63 r ccs
  let y2 := (y <<< (1 : UInt64)) - nzBit64 y
  (y2 >>> sClamped) &&& (~~~ge64)

/-- Constant-time Falcon `BerExp(x, ccs)`: returns `true` with probability `ccs * exp(-max(x, 0))`
    for finite `x` and `ccs ∈ (0, 1]` using `SoftF64.fprExpmP63`. -/
def berExp (x ccs : SoftF64) (prng : Shake256Prng) : Bool × Shake256Prng :=
  let z := berExpThreshold x ccs
  let (w, prng') := prng.nextU64
  let accBit := ultMask64 w z &&& (1 : UInt64)
  (accBit == (1 : UInt64), prng')

/-- Bounded constant-time rejection loop for `samplerZ`. -/
def samplerZLoop (s : Int64) (r ccs dss : SoftF64) :
    Nat → Shake256Prng → Int64 × Shake256Prng
  | 0, prng => (s, prng)
  | fuel + 1, prng =>
    let (z0U, prng1) := baseSampler prng
    let (bByte, prng2) := prng1.nextByte
    let bU : UInt64 := (bByte &&& 1).toUInt64
    let bMask : UInt64 := (0 : UInt64) - bU
    -- If b = 0: z = -z0; if b = 1: z = 1 + z0.
    let zU : UInt64 := ctSelect64 bMask ((1 : UInt64) + z0U) ((0 : UInt64) - z0U)
    let z : Int64 := zU.toInt64
    let diff := sub (ofInt64 z) r
    let term1 := mul (mul diff diff) dss
    let z0F := ofInt64 z0U.toInt64
    let term2 := mul (mul z0F z0F) inv2SigmaMaxSq
    let x := sub term1 term2
    let (ok, prng3) := berExp x ccs prng2
    if ok then (s + z, prng3)
    else samplerZLoop s r ccs dss fuel prng3

/-- Falcon discrete Gaussian sampler `SamplerZ(μ, σ', σ_min)` over `SoftF64`. -/
def samplerZ (mu sigmaLeaf sigmaMin : SoftF64) (prng : Shake256Prng) :
    Int64 × Shake256Prng :=
  let s := floorInt64 mu
  let r := sub mu (ofInt64 s)
  let isigma := div one sigmaLeaf
  let ccs := mul sigmaMin isigma
  let dss := half (mul isigma isigma)
  samplerZLoop s r ccs dss 256 prng

/-! ## 3. Recursive Fast Fourier Sampling (`ffSampling`) over `SoftF64` -/

/-- Recursive fast Fourier sampling for one FFT polynomial against its `LdlTree`. -/
def ffSamplingPoly (sigmaMin : SoftF64) :
    Nat → PolyF64 → LdlTree → Shake256Prng → PolyF64 × Shake256Prng
  | _, t, LdlTree.leaf sigmaLeaf, prng =>
    let (z, prng') := samplerZ (PolyF64.get t 0) sigmaLeaf sigmaMin prng
    (#[ofInt64 z], prng')
  | logn, t, LdlTree.node l10 left right, prng =>
    let (t0, t1) := splitFFT logn t
    let (z1, prng1) := ffSamplingPoly sigmaMin (logn - 1) t1 right prng
    let t0' := polyAddFFT t0 (polyMulFFT (logn - 1) (polySubFFT t1 z1) l10)
    let (z0, prng2) := ffSamplingPoly sigmaMin (logn - 1) t0' left prng1
    (mergeFFT logn z0 z1, prng2)

/-- Top-level Falcon `ffSampling` for the 2×2 NTRU basis. -/
def ffSamplingTop (eb : ExpandedBasis) (sigmaMin : SoftF64)
    (t0 t1 : PolyF64) (prng : Shake256Prng) : (PolyF64 × PolyF64) × Shake256Prng :=
  let (z1, prng1) := ffSamplingPoly sigmaMin eb.logn t1 eb.rightTree prng
  let t0' := polyAddFFT t0 (polyMulFFT eb.logn (polySubFFT t1 z1) eb.l10Top)
  let (z0, prng2) := ffSamplingPoly sigmaMin eb.logn t0' eb.leftTree prng1
  ((z0, z1), prng2)

/-! ## 4. Integer ↔ Mod-`q` Conversions & Norm Calculations -/

/-- Branchless full-width 32-bit unsigned Barrett reduction modulo `q = 12289`
    using `m = ⌊2^45 / 12289⌋ = 2863078532`. Exact for EVERY `a : UInt32` (`a < 2^32`). -/
@[inline] def barrettReduce32 (a : UInt32) : UInt32 :=
  let t := ((a.toUInt64 * (2863078532 : UInt64)) >>> (45 : UInt64)).toUInt32
  condSubQ (a - t * qU32)

/-- Map any signed `Int32` to its canonical residue in `[0, q - 1]` strictly branchlessly.
    Uses `2^32 ≡ -1337 (mod 12289)` (`2^32 + 1337 = 349497 * 12289`) so negative values
    (`u = x + 2^32`, sign bit `1`) add `1337` via an arithmetic sign-bit mask. Zero `if x < 0`
    branch and zero arbitrary-precision `Int` division. -/
@[inline] def int32ToModQ (x : Int32) : UInt32 :=
  let u := x.toUInt32
  let r := barrettReduce32 u
  let negMask := (0 : UInt32) - (u >>> (31 : UInt32))
  condSubQ (r + (negMask &&& (1337 : UInt32)))

/-- Lift canonical residue `v ∈ [0, q - 1]` to centered `Int32 ∈ [-6144, 6144]` branchlessly. -/
@[inline] def modQToCentered (v : UInt32) : Int32 :=
  let gtMask := (0 : UInt32) - ((qHalfU32 - v) >>> (31 : UInt32))
  (v - (gtMask &&& qU32)).toInt32

/-- Convert an `Array Int32` polynomial to canonical `Poly` modulo `q = 12289`. -/
def polyToModQ (a : Array Int32) : Poly :=
  a.map int32ToModQ

/-- Center a canonical `Poly` into `Array Int32` with entries in `[-6144, 6144]`. -/
def centerPoly (a : Poly) : Array Int32 :=
  a.map modQToCentered

/-- Squared Euclidean norm `‖a‖² = ∑ a[i]²` of a signed integer polynomial. -/
def polyNormSq (a : Array Int32) : Nat :=
  a.foldl (fun acc x => acc + x.toInt.natAbs * x.toInt.natAbs) 0

/-- Combined squared Euclidean norm `‖s1‖² + ‖s2‖²`. -/
def normSqPair (s1 s2 : Array Int32) : Nat :=
  polyNormSq s1 + polyNormSq s2

/-- Constant-time branchless squared-norm check: returns `0xFFFFFFFFFFFFFFFF` iff
    `‖s1‖² + ‖s2‖² ≤ bound`, else `0`. Uses fixed-width `Int64`/`UInt64` arithmetic
    with branchless overflow tracking (zero sign branches, zero early exit). -/
def normSqPairLeMaskCt (s1 s2 : Array Int32) (bound : UInt64) : UInt64 :=
  Id.run do
    let mut acc : UInt64 := 0
    let mut overflow : UInt64 := 0
    for i in [0:s1.size] do
      let xi : Int64 := (if h : i < s1.size then s1[i]'h else 0).toInt64
      let sq : UInt64 := (xi * xi).toUInt64
      let next := acc + sq
      overflow := overflow ||| ultMask64 next acc
      acc := next
    for i in [0:s2.size] do
      let xi : Int64 := (if h : i < s2.size then s2[i]'h else 0).toInt64
      let sq : UInt64 := (xi * xi).toUInt64
      let next := acc + sq
      overflow := overflow ||| ultMask64 next acc
      acc := next
    return (~~~(ultMask64 bound acc)) &&& (~~~overflow)

/-! ## 5. Secret Basis, Public Key Derivation & Signing -/

/-- NTRU secret key basis `(f, g, F, G)` satisfying `f*G - g*F = q mod (X^n + 1)`. -/
structure SecretBasis where
  params : Params
  f      : Array Int32
  g      : Array Int32
  F      : Array Int32
  G      : Array Int32
  deriving BEq, DecidableEq, Inhabited

/-- Branchless mask: `0xFFFFFFFFFFFFFFFF` iff every element of `a` is non-zero, else `0`. -/
def allNonZeroMaskU32 (a : Poly) : UInt64 :=
  Id.run do
    let mut acc : UInt64 := 0xFFFFFFFFFFFFFFFF
    for i in [0:a.size] do
      let c := if h : i < a.size then a[i]'h else 0
      acc := acc &&& nzMask64 c.toUInt64
    return acc

/-- Branchless mask: `0xFFFFFFFFFFFFFFFF` iff every `x ∈ a` satisfies `|x| ≤ 32767`
    (ensuring exact non-overflowing fixed-width `Int64` accumulation in
    `polyMulNegacyclicInt64` for all `n ≤ 4096`). -/
def allCoeffAbsLe32767Mask (a : Array Int32) : UInt64 :=
  Id.run do
    let mut ok : UInt64 := 0xFFFFFFFFFFFFFFFF
    for i in [0:a.size] do
      let x := if h : i < a.size then a[i]'h else 0
      let shifted : UInt64 := (x.toInt64 + (32767 : Int64)).toUInt64
      ok := ok &&& ultMask64 shifted (65535 : UInt64)
    return ok

/-- Constant-time exact schoolbook negacyclic multiplication over `ℤ[X] / (X^n + 1)`
    using fixed-width `Int64` accumulators. Unconditionally executes all `n × n`
    multiply-accumulate steps (zero secret-zero skipping). Exact whenever
    `n * max|a| * max|b| < 2^63` (e.g., `n ≤ 4096` and `|a[i]|, |b[j]| ≤ 32767`). -/
def polyMulNegacyclicInt64 (a b : Array Int32) : Array Int64 :=
  let n := a.size
  Id.run do
    let mut out : Array Int64 := Array.replicate n 0
    for i in [0:n] do
      let ai : Int64 := (if h : i < a.size then a[i]'h else 0).toInt64
      for j in [0 : n - i] do
        let bj : Int64 := (if h : j < b.size then b[j]'h else 0).toInt64
        let k := i + j
        let cur := if h : k < out.size then out[k]'h else 0
        out := out.set! k (cur + ai * bj)
      for j in [n - i : n] do
        let bj : Int64 := (if h : j < b.size then b[j]'h else 0).toInt64
        let idx := i + j - n
        let cur := if h : idx < out.size then out[idx]'h else 0
        out := out.set! idx (cur - ai * bj)
    return out

/-- Exact schoolbook negacyclic multiplication over `ℤ[X] / (X^n + 1)` (constant-time
    unconditional `n × n` fixed-width `Int64` accumulation, zero secret-zero skipping). -/
def polyMulNegacyclicInt (a b : Array Int32) : Array Int :=
  (polyMulNegacyclicInt64 a b).map Int64.toInt

/-- Verify that `sk` is a valid NTRU basis in constant time over all secret coefficients:
    - exact public lengths `f.size = g.size = F.size = G.size = p.n` (`n ≤ 4096`),
    - coefficient magnitude bound `|c| ≤ 32767` (preventing `Int64` overflow),
    - `f` is invertible in `ℤ_q[X] / (X^n + 1)` (branchless all-nonzero NTT scan),
    - exact integer NTRU equation `f * G - g * F = q` in `ℤ[X] / (X^n + 1)` (branchless XOR-OR). -/
def checkNtruBasis (sk : SecretBasis) : Bool :=
  let n := sk.params.n
  if n > 4096 || sk.f.size != n || sk.g.size != n || sk.F.size != n || sk.G.size != n then false
  else
    let boundMask :=
      allCoeffAbsLe32767Mask sk.f &&&
      allCoeffAbsLe32767Mask sk.g &&&
      allCoeffAbsLe32767Mask sk.F &&&
      allCoeffAbsLe32767Mask sk.G
    let fNtt := ntt sk.params.logn (polyToModQ sk.f)
    let fInvMask := allNonZeroMaskU32 fNtt
    let fG := polyMulNegacyclicInt64 sk.f sk.G
    let gF := polyMulNegacyclicInt64 sk.g sk.F
    let diffAcc : UInt64 := Id.run do
      let mut acc : UInt64 := 0
      for i in [0:n] do
        let a := if h : i < fG.size then fG[i]'h else 0
        let b := if h : i < gF.size then gF[i]'h else 0
        let lhs : UInt64 := (a - b).toUInt64
        let expected : UInt64 := if i == 0 then qU64 else 0
        acc := acc ||| (lhs ^^^ expected)
      return acc
    let eqMask := ~~~(nzMask64 diffAcc)
    (boundMask &&& fInvMask &&& eqMask) == 0xFFFFFFFFFFFFFFFF

/-- Derive canonical encoded public key `pk = pkEncode(g * f^{-1} mod q)` from `SecretBasis`. -/
def publicKeyFromBasis (sk : SecretBasis) : Option ByteArray :=
  let n := sk.params.n
  if sk.f.size != n || sk.g.size != n then none
  else
    let fNtt := ntt sk.params.logn (polyToModQ sk.f)
    if allNonZeroMaskU32 fNtt != 0xFFFFFFFFFFFFFFFF then none
    else
      let gNtt := ntt sk.params.logn (polyToModQ sk.g)
      let fInvNtt := fNtt.map invModQ
      let h := intt sk.params.logn (pointwiseMul gNtt fInvNtt)
      some (pkEncode sk.params h)

/-- Pre-expanded Falcon signing key (`params` + `ExpandedBasis` over `SoftF64`). -/
structure ExpandedKey where
  params : Params
  basis  : ExpandedBasis
  deriving Inhabited

/-- Expand an NTRU `SecretBasis` into its `SoftF64` FFT basis and normalized `ffLDL` tree. -/
def expandSecretKey (sk : SecretBasis) : ExpandedKey :=
  { params := sk.params
    basis  := buildExpandedBasis sk.params.logn (ofBits sk.params.sigmaBits) sk.f sk.g sk.F sk.G }

/-- Signing rejection loop (samples `(z0, z1)`, computes short `(s1, s2)`, checks BOTH
    `‖s1‖² + ‖s2‖² ≤ β²` and compressed Golomb-Rice size `≤ compLen` branchlessly BEFORE
    calling `sigEncode`, ensuring variable-length Golomb-Rice unary packing NEVER executes
    on rejected secret `s2` candidates). -/
def signLoop (ek : ExpandedKey) (nonce : ByteArray) (t0 t1 : PolyF64) :
    Nat → Shake256Prng → Option ByteArray
  | 0, _ => none
  | fuel + 1, prng =>
    let p := ek.params
    let eb := ek.basis
    let ((z0, z1), prng') := ffSamplingTop eb (ofBits p.sigmaMinBits) t0 t1 prng
    let e0 := polySubFFT t0 z0
    let e1 := polySubFFT t1 z1
    let s1Hat := polyAddFFT (polyMulFFT p.logn e0 eb.b00) (polyMulFFT p.logn e1 eb.b10)
    let s2Hat := polyAddFFT (polyMulFFT p.logn e0 eb.b01) (polyMulFFT p.logn e1 eb.b11)
    let s1 := (ifft p.logn s1Hat).map (fun v => (rintInt64 v).toInt32)
    let s2 := (ifft p.logn s2Hat).map (fun v => (rintInt64 v).toInt32)
    let normMask := normSqPairLeMaskCt s1 s2 p.betaSq.toUInt64
    let compMask := compCanEncodeMaskCt p.compLen s2
    let okMask := normMask &&& compMask
    if okMask == 0xFFFFFFFFFFFFFFFF then
      match sigEncode p nonce s2 with
      | some sig => some sig
      | none => signLoop ek nonce t0 t1 fuel prng'
    else
      signLoop ek nonce t0 t1 fuel prng'

/-- Deterministic constant-time signing with a pre-expanded `ExpandedKey`,
    explicit 40-byte `nonce`, and explicit CSPRNG `seed`. -/
def signExpanded (ek : ExpandedKey) (msg nonce seed : ByteArray) : Option ByteArray :=
  if nonce.size != nonceSize then none
  else
    let p := ek.params
    let eb := ek.basis
    let c := hashToPoint p.n nonce msg
    let cHat := fft p.logn (polyOfUInt32 c)
    -- Target `(t0, t1) = (c, 0) · B^{-1} = ((1/q) * c * b11, -(1/q) * c * b01)`.
    let t0 := polyScaleFFT invQ (polyMulFFT p.logn cHat eb.b11)
    let t1 := polyScaleFFT (neg invQ) (polyMulFFT p.logn cHat eb.b01)
    let prng := Shake256Prng.init (seed ++ nonce ++ msg)
    signLoop ek nonce t0 t1 64 prng

/-- Convenience one-shot signing from an unexpanded `SecretBasis`. -/
def sign (sk : SecretBasis) (msg nonce seed : ByteArray) : Option ByteArray :=
  signExpanded (expandSecretKey sk) msg nonce seed

/-! ## 6. Strict Integer-Only Verification (`verify`) & Formal Soundness Proof -/

/-- Recover centered `s1 ≡ c - s2 * h (mod q)` purely via mod-`q` NTT (zero FP). -/
def recoverS1 (logn : Nat) (h c : Poly) (s2 : Array Int32) : Array Int32 :=
  centerPoly (polySub c (polyMulModQ logn (polyToModQ s2) h))

/-- Strict NIST FIPS 206 / Falcon verification using integer-only mod-`q` NTT.
    Checks:
    1. Canonical `pk` decoding (`pkSize`, header byte `0x00 + logn`, all coeffs `< 12289`).
    2. Canonical `sig` decoding (`sigMax`, header byte `0x30 + logn`, valid Golomb-Rice,
       no `-0`, all trailing padding bits `0`, exact length `n`).
    3. Exact Euclidean norm bound `‖s1‖² + ‖s2‖² ≤ β²` where `s1 = (c - s2 * h) mod± q`. -/
def verify (p : Params) (pk msg sig : ByteArray) : Bool :=
  match pkDecode p pk, sigDecode p sig with
  | some h, some (nonce, s2) =>
    let c := hashToPoint p.n nonce msg
    let s1 := recoverS1 p.logn h c s2
    decide (normSqPair s1 s2 ≤ p.betaSq)
  | _, _ => false

/-! ### Formal Proof of `verify_sound_norm_bound` -/

private theorem barrett32_nat_bound (a : Nat) (ha : a < 2 ^ 32) :
    let k := (a * 2863078532) / 2 ^ 45
    k * 12289 ≤ a ∧ a - k * 12289 < 24578 := by
  intro k
  constructor
  · have h1 : k * 2 ^ 45 ≤ a * 2863078532 := Nat.div_mul_le_self (a * 2863078532) (2 ^ 45)
    have h2 : (k * 12289) * 2 ^ 45 ≤ a * 2 ^ 45 := by
      calc (k * 12289) * 2 ^ 45 = (k * 2 ^ 45) * 12289 := by ac_rfl
        _ ≤ (a * 2863078532) * 12289 := Nat.mul_le_mul_right 12289 h1
        _ = a * (2863078532 * 12289) := by ac_rfl
        _ ≤ a * 2 ^ 45 := Nat.mul_le_mul_left a (by decide)
    exact Nat.le_of_mul_le_mul_right h2 (by decide)
  · have h1 : a * 2863078532 < (k + 1) * 2 ^ 45 := by
      have hd := Nat.div_add_mod (a * 2863078532) (2 ^ 45)
      have hm := Nat.mod_lt (a * 2863078532) (by decide : 0 < 2 ^ 45)
      have hc : (k + 1) * 2 ^ 45 = 2 ^ 45 * k + 2 ^ 45 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : a * 2 ^ 45 < ((k + 2) * 12289) * 2 ^ 45 := by
      have hconst : (2 ^ 45 : Nat) = 2863078532 * 12289 + 9084 := by decide
      calc a * 2 ^ 45 = a * (2863078532 * 12289 + 9084) := by rw [hconst]
        _ = (a * 2863078532) * 12289 + a * 9084 := by rw [Nat.mul_add, Nat.mul_assoc]
        _ < (k + 1) * 2 ^ 45 * 12289 + 2 ^ 32 * 9084 :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 (by decide))
              (Nat.mul_lt_mul_of_pos_right ha (by decide))
        _ < (k + 1) * 2 ^ 45 * 12289 + 2 ^ 45 * 12289 :=
            Nat.add_lt_add_left (by decide : 2 ^ 32 * 9084 < 2 ^ 45 * 12289) _
        _ = ((k + 2) * 12289) * 2 ^ 45 := by
            rw [Nat.add_mul (k + 1) 1 12289, Nat.one_mul,
                Nat.add_mul ((k + 1) * 12289) 12289 (2 ^ 45),
                Nat.mul_comm (2 ^ 45) 12289,
                Nat.mul_right_comm (k + 1) (2 ^ 45) 12289]
    have hlt : a < (k + 2) * 12289 := Nat.lt_of_mul_lt_mul_right h2
    have hmul : (k + 2) * 12289 = k * 12289 + 24578 := by rw [Nat.add_mul]
    omega

/-- Exactness of branchless full-width 32-bit Barrett reduction modulo `q = 12289`. -/
theorem barrettReduce32_eq_mod (a : UInt32) :
    (barrettReduce32 a).toNat = a.toNat % q := by
  unfold barrettReduce32 qU32
  dsimp only
  have hq : q = 12289 := rfl
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hprod_lt : a.toNat * 2863078532 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (by decide)) (by decide)
  have hmul : (a.toUInt64 * (2863078532 : UInt64)).toNat = a.toNat * 2863078532 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have hm : (2863078532 : UInt64).toNat = 2863078532 := rfl
    rw [hm]; exact Nat.mod_eq_of_lt hprod_lt
  have hb := barrett32_nat_bound a.toNat ha
  dsimp only at hb
  have hk_lt : (a.toNat * 2863078532) / 2 ^ 45 < 2 ^ 32 := by omega
  have ht : (((a.toUInt64 * (2863078532 : UInt64)) >>> (45 : UInt64)).toUInt32).toNat =
      (a.toNat * 2863078532) / 2 ^ 45 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hmul]
    have h45 : (45 : UInt64).toNat % 64 = 45 := rfl
    rw [h45, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt hk_lt
  have htq : ((((a.toUInt64 * (2863078532 : UInt64)) >>> (45 : UInt64)).toUInt32) * (12289 : UInt32)).toNat =
      ((a.toNat * 2863078532) / 2 ^ 45) * 12289 := by
    rw [UInt32.toNat_mul, ht]
    have h12 : (12289 : UInt32).toNat = 12289 := rfl
    rw [h12]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb.1 ha)
  have hsub : (a - (((a.toUInt64 * (2863078532 : UInt64)) >>> (45 : UInt64)).toUInt32) * (12289 : UInt32)).toNat =
      a.toNat - ((a.toNat * 2863078532) / 2 ^ 45) * 12289 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [htq]; exact hb.1)), htq]
  rw [condSubQ_eq_mod _ (by rw [hsub, hq]; exact hb.2), hsub, hq]
  calc (a.toNat - ((a.toNat * 2863078532) / 2 ^ 45) * 12289) % 12289
      = ((a.toNat - ((a.toNat * 2863078532) / 2 ^ 45) * 12289) +
         ((a.toNat * 2863078532) / 2 ^ 45) * 12289) % 12289 :=
        (Nat.add_mul_mod_self_right _ _ _).symm
    _ = a.toNat % 12289 := by rw [Nat.sub_add_cancel hb.1]

/-- Exactness of branchless `int32ToModQ` against mathematical `x.toInt % q` across all `Int32`. -/
theorem int32ToModQ_eq_emod (x : Int32) :
    ((int32ToModQ x).toNat : Int) = x.toInt % (q : Int) := by
  unfold int32ToModQ
  dsimp only
  have hq : q = 12289 := rfl
  have hr := barrettReduce32_eq_mod x.toUInt32
  have hr_lt : (barrettReduce32 x.toUInt32).toNat < 12289 := by
    rw [hr, hq]; exact Nat.mod_lt _ (by decide)
  have hu_lt : x.toUInt32.toNat < 2 ^ 32 := x.toUInt32.toNat_lt
  have hsh : (x.toUInt32 >>> (31 : UInt32)).toNat = x.toUInt32.toNat / 2 ^ 31 := by
    rw [UInt32.toNat_shiftRight]
    have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
    rw [h31, Nat.shiftRight_eq_div_pow]
  have htoInt : x.toInt =
      if x.toUInt32.toNat < 2 ^ 31 then (x.toUInt32.toNat : Int)
      else (x.toUInt32.toNat : Int) - 2 ^ 32 := by
    have hbv : x.toInt = x.toBitVec.toInt := rfl
    have hbu : x.toUInt32.toNat = x.toBitVec.toNat := rfl
    rw [hbv, hbu, BitVec.toInt_eq_toNat_cond]
    by_cases hlt : x.toBitVec.toNat < 2 ^ 31
    · have h2 : 2 * x.toBitVec.toNat < 2 ^ 32 := by omega
      simp [hlt, h2]
    · have h2 : ¬ 2 * x.toBitVec.toNat < 2 ^ 32 := by omega
      simp [hlt, h2]
  by_cases hpos : x.toUInt32.toNat < 2 ^ 31
  · have hdiv0 : x.toUInt32.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt hpos
    have hmask : (0 : UInt32) - (x.toUInt32 >>> (31 : UInt32)) = 0 := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub, hsh, hdiv0]; decide
    rw [hmask]
    have hzero : ((0 : UInt32) &&& (1337 : UInt32)) = 0 := by decide
    rw [hzero, UInt32.add_zero, condSubQ_eq_mod _ (by rw [hq]; omega), hr, htoInt, ite_eq_left hpos]
    rw [hq]; omega
  · have hdiv1 : x.toUInt32.toNat / 2 ^ 31 = 1 :=
      Nat.div_eq_of_lt_le (by omega) hu_lt
    have hmask : (0 : UInt32) - (x.toUInt32 >>> (31 : UInt32)) = 0xFFFFFFFF := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub, hsh, hdiv1]; decide
    rw [hmask]
    have hand : ((0xFFFFFFFF : UInt32) &&& (1337 : UInt32)) = 1337 := by decide
    rw [hand]
    have hadd : (barrettReduce32 x.toUInt32 + (1337 : UInt32)).toNat =
        x.toUInt32.toNat % 12289 + 1337 := by
      rw [UInt32.toNat_add, hr, hq]
      have h1337 : (1337 : UInt32).toNat = 1337 := rfl
      rw [h1337]; exact Nat.mod_eq_of_lt (by omega)
    rw [condSubQ_eq_mod _ (by rw [hadd, hq]; omega), hadd, hq, htoInt, ite_eq_right hpos]
    have hmod_nat : (x.toUInt32.toNat % 12289 + 1337) % 12289 = (x.toUInt32.toNat + 1337) % 12289 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 12289), ← Nat.add_mod]
    rw [hmod_nat]
    have hcong : ((x.toUInt32.toNat : Int) - 2 ^ 32) + (12289 : Int) * 349497 =
        ((x.toUInt32.toNat + 1337 : Nat) : Int) := by omega
    have heq : ((x.toUInt32.toNat : Int) - 2 ^ 32) % 12289 =
        (((x.toUInt32.toNat + 1337 : Nat) : Int)) % 12289 := by
      rw [← hcong, Int.add_mul_emod_self_left]
    change (((x.toUInt32.toNat + 1337) % 12289 : Nat) : Int) =
      ((x.toUInt32.toNat : Int) - 2 ^ 32) % 12289
    rw [heq]; omega

private theorem int32ToModQ_lt (x : Int32) : (int32ToModQ x).toNat < q := by
  have h := int32ToModQ_eq_emod x
  have hq : (q : Int) = 12289 := rfl
  have hlt : x.toInt % (q : Int) < (q : Int) := Int.emod_lt_of_pos x.toInt (by decide)
  omega

private theorem int32ToModQ_modQToCentered (v : UInt32) (hv : v.toNat < q) :
    int32ToModQ (modQToCentered v) = v := by
  unfold int32ToModQ modQToCentered qHalfU32 qU32
  dsimp only
  have hq : q = 12289 := rfl
  have hv_lt : v.toNat < 12289 := hv
  have hrt : ∀ u : UInt32, u.toInt32.toUInt32 = u := fun _ => rfl
  rw [hrt]
  by_cases hgt : v.toNat > 6144
  · have hsub_half : ((6144 : UInt32) - v).toNat = 2 ^ 32 + 6144 - v.toNat := by
      rw [UInt32.toNat_sub]; change (2 ^ 32 - v.toNat + 6144) % 2 ^ 32 = _; omega
    have hsh1 : (((6144 : UInt32) - v) >>> (31 : UInt32)).toNat = 1 := by
      rw [UInt32.toNat_shiftRight, hsub_half]
      have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
      rw [h31, Nat.shiftRight_eq_div_pow]; omega
    have hgtMask : (0 : UInt32) - (((6144 : UInt32) - v) >>> (31 : UInt32)) = 0xFFFFFFFF := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub, hsh1]; decide
    rw [hgtMask]
    have handQ : ((0xFFFFFFFF : UInt32) &&& (12289 : UInt32)) = 12289 := by decide
    rw [handQ]
    have hsubQ : (v - (12289 : UInt32)).toNat = 2 ^ 32 + v.toNat - 12289 := by
      rw [UInt32.toNat_sub]; change (2 ^ 32 - 12289 + v.toNat) % 2 ^ 32 = _; omega
    have hsh2 : ((v - (12289 : UInt32)) >>> (31 : UInt32)).toNat = 1 := by
      rw [UInt32.toNat_shiftRight, hsubQ]
      have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
      rw [h31, Nat.shiftRight_eq_div_pow]; omega
    have hnegMask : (0 : UInt32) - ((v - (12289 : UInt32)) >>> (31 : UInt32)) = 0xFFFFFFFF := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub, hsh2]; decide
    rw [hnegMask]
    have hand1337 : ((0xFFFFFFFF : UInt32) &&& (1337 : UInt32)) = 1337 := by decide
    rw [hand1337]
    have hbr := barrettReduce32_eq_mod (v - (12289 : UInt32))
    rw [hsubQ, hq] at hbr
    have hadd : (barrettReduce32 (v - (12289 : UInt32)) + (1337 : UInt32)).toNat =
        (2 ^ 32 + v.toNat - 12289) % 12289 + 1337 := by
      rw [UInt32.toNat_add, hbr]
      have h1337 : (1337 : UInt32).toNat = 1337 := rfl
      have hmodlt : (2 ^ 32 + v.toNat - 12289) % 12289 < 12289 := Nat.mod_lt _ (by decide)
      rw [h1337]; exact Nat.mod_eq_of_lt (by omega)
    apply UInt32.toNat_inj.mp
    rw [condSubQ_eq_mod _ (by rw [hadd, hq]; have := Nat.mod_lt (2 ^ 32 + v.toNat - 12289) (by decide : 0 < 12289); omega),
        hadd, hq]
    have hcomb : ((2 ^ 32 + v.toNat - 12289) % 12289 + 1337) % 12289 =
        (2 ^ 32 + v.toNat - 12289 + 1337) % 12289 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 12289), ← Nat.add_mod]
    rw [hcomb, show 2 ^ 32 + v.toNat - 12289 + 1337 = v.toNat + 349496 * 12289 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_lt]
  · have hsub_half : ((6144 : UInt32) - v).toNat = 6144 - v.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change v.toNat ≤ 6144; omega))]
      rfl
    have hsh1 : (((6144 : UInt32) - v) >>> (31 : UInt32)).toNat = 0 := by
      rw [UInt32.toNat_shiftRight, hsub_half]
      have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
      rw [h31, Nat.shiftRight_eq_div_pow]; omega
    have hgtMask : (0 : UInt32) - (((6144 : UInt32) - v) >>> (31 : UInt32)) = 0 := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub, hsh1]; decide
    rw [hgtMask]
    have handQ : ((0 : UInt32) &&& (12289 : UInt32)) = 0 := by decide
    rw [handQ, UInt32.sub_zero]
    have hsh2 : (v >>> (31 : UInt32)).toNat = 0 := by
      rw [UInt32.toNat_shiftRight]
      have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
      rw [h31, Nat.shiftRight_eq_div_pow]; omega
    have hnegMask : (0 : UInt32) - (v >>> (31 : UInt32)) = 0 := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub, hsh2]; decide
    rw [hnegMask]
    have hand1337 : ((0 : UInt32) &&& (1337 : UInt32)) = 0 := by decide
    rw [hand1337, UInt32.add_zero]
    apply UInt32.toNat_inj.mp
    have hbr := barrettReduce32_eq_mod v
    rw [condSubQ_eq_mod _ (by rw [hbr, hq]; omega), hbr, hq,
        Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hv_lt]

/-- Formal proof that `berExpThreshold` eliminates the `0⁻` discontinuity:
    for EVERY negative `SoftF64` (sign bit `1`, including `-1e-16` and `-0.0`),
    `berExpThreshold x ccs` equals `berExpThreshold zero ccs` identically. -/
theorem berExpThreshold_neg_eq_zero (x ccs : SoftF64) (hneg : x.bits.toNat ≥ 2 ^ 63) :
    berExpThreshold x ccs = berExpThreshold zero ccs := by
  unfold berExpThreshold
  have hsgn_x : sgnMask64 x.bits = 0xFFFFFFFFFFFFFFFF := by
    unfold sgnMask64
    have hlt := x.bits.toNat_lt
    have hsh : (x.bits >>> (63 : UInt64)).toNat = 1 := by
      rw [UInt64.toNat_shiftRight]
      have h63 : (63 : UInt64).toNat % 64 = 63 := rfl
      rw [h63, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt_le (by omega) hlt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, hsh]; decide
  have hsgn_0 : sgnMask64 zero.bits = 0 := by decide
  have hsel_x : ctSelect64 0xFFFFFFFFFFFFFFFF zero.bits x.bits = zero.bits := by
    unfold ctSelect64 zero
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD i = true := by
      have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
      rw [hall, BitVec.getLsbD_allOnes]; simp [hi]
    have h0 : (0x0000000000000000 : UInt64).toBitVec.getLsbD i = false := by
      have hz : (0x0000000000000000 : UInt64).toBitVec = 0 := rfl
      rw [hz]; simp
    rw [h1, h0, Bool.true_and, Bool.false_xor, Bool.xor_self]
  have hsel_0 : ctSelect64 0 zero.bits zero.bits = zero.bits := by decide
  simp only [hsgn_x, hsgn_0, hsel_x, hsel_0]

private theorem polyToModQ_canon (n : Nat) (a : Array Int32) (ha : a.size = n) :
    (polyToModQ a).IsCanonical n := by
  refine ⟨by simp [polyToModQ, ha], fun i hi => ?_⟩
  unfold Poly.coeff
  have hsz : i < (polyToModQ a).size := by simp [polyToModQ, ha, hi]
  rw [dite_eq_left hsz]
  simp only [polyToModQ, Array.getElem_map]
  exact int32ToModQ_lt _

private theorem polyToModQ_centerPoly (n : Nat) (a : Poly) (ha : a.IsCanonical n) :
    polyToModQ (centerPoly a) = a := by
  unfold polyToModQ centerPoly
  rw [Array.map_map]
  apply Array.ext (by simp)
  intro i hi1 hi2
  simp only [Array.getElem_map, Function.comp_apply]
  have hlt : a[i].toNat < q := by
    have h := ha.2 i (by rw [← ha.1]; exact hi2)
    simpa [Poly.coeff, hi2] using h
  exact int32ToModQ_modQToCentered a[i] hlt

/-- Formal verification soundness theorem:
    Whenever `verify p pk msg sig = true` (for valid parameter set `p.logn ≤ 10 ∧ p.n = 2 ^ p.logn`),
    there exist canonical public key `h`, 40-byte `nonce`, and bounded signature vector `s2` such that:
    1. `pkDecode p pk = some h` and `sigDecode p sig = some (nonce, s2)`;
    2. `‖s1‖² + ‖s2‖² ≤ p.betaSq` for recovered `s1 = recoverS1 p.logn h c s2`;
    3. Exact NTRU verification congruence `s1 + s2 * h = c` in `ℤ_12289[X] / (X^n + 1)`. -/
theorem verify_sound_norm_bound (p : Params) (pk msg sig : ByteArray)
    (hlog : p.logn ≤ 10) (hn : p.n = 2 ^ p.logn)
    (hv : verify p pk msg sig = true) :
    ∃ h nonce s2,
      pkDecode p pk = some h ∧
      sigDecode p sig = some (nonce, s2) ∧
      let c := hashToPoint p.n nonce msg
      let s1 := recoverS1 p.logn h c s2
      normSqPair s1 s2 ≤ p.betaSq ∧
      polyAdd (polyToModQ s1) (polyMulModQ p.logn (polyToModQ s2) h) = c := by
  unfold verify at hv
  cases hpk : pkDecode p pk with
  | none => rw [hpk] at hv; simp at hv
  | some h =>
    cases hsig : sigDecode p sig with
    | none => rw [hpk, hsig] at hv; simp at hv
    | some pair =>
      rcases pair with ⟨nonce, s2⟩
      rw [hpk, hsig] at hv
      dsimp only at hv
      have hnorm : normSqPair (recoverS1 p.logn h (hashToPoint p.n nonce msg) s2) s2 ≤ p.betaSq :=
        of_decide_eq_true hv
      refine ⟨h, nonce, s2, rfl, rfl, hnorm, ?_⟩
      have hh_c : h.IsCanonical (2 ^ p.logn) := by
        rw [← hn]; exact pkDecode_canon p pk h hpk
      have hc_c : (hashToPoint p.n nonce msg).IsCanonical (2 ^ p.logn) := by
        rw [← hn]; exact hashToPoint_canon p.n nonce msg
      have hs2_sz : s2.size = 2 ^ p.logn := by
        rw [← hn]; exact (sigDecode_s2_size p sig nonce s2 hsig).2
      have hs2_c : (polyToModQ s2).IsCanonical (2 ^ p.logn) :=
        polyToModQ_canon (2 ^ p.logn) s2 hs2_sz
      have hmul_c : (polyMulModQ p.logn (polyToModQ s2) h).IsCanonical (2 ^ p.logn) :=
        polyMulModQ_canon p.logn hlog _ _ hs2_c hh_c
      have hsub_c : (polySub (hashToPoint p.n nonce msg)
          (polyMulModQ p.logn (polyToModQ s2) h)).IsCanonical (2 ^ p.logn) :=
        polySub_canon (2 ^ p.logn) _ _ hc_c hmul_c
      unfold recoverS1
      rw [polyToModQ_centerPoly (2 ^ p.logn) _ hsub_c]
      exact polyAdd_polySub (2 ^ p.logn) _ _ hc_c hmul_c

end Cryptix.CertiFNDSA.Core
