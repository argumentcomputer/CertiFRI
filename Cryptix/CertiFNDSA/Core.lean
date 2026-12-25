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

/-- Constant-time Falcon `BerExp(x, ccs)`: returns `true` with probability `ccs * exp(-x)`
    for `x ≥ 0` and `ccs ∈ (0, 1]` using `SoftF64.fprExpmP63`. -/
def berExp (x ccs : SoftF64) (prng : Shake256Prng) : Bool × Shake256Prng :=
  let s := floorInt64 (mul x invLn2)
  let r := sub x (mul (ofInt64 s) ln2)
  let sU := s.toUInt64
  let isNeg := sgnMask64 sU
  let sPos := sU &&& (~~~isNeg)
  let ge64 := ~~~(ultMask64 sPos (64 : UInt64))
  let sClamped := ctSelect64 ge64 (63 : UInt64) sPos
  let y := fprExpmP63 r ccs
  let y2 := (y <<< (1 : UInt64)) - nzBit64 y
  let z := (y2 >>> sClamped) &&& (~~~ge64)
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

/-- Map any signed `Int32` to its canonical residue in `[0, q - 1]`. -/
@[inline] def int32ToModQ (x : Int32) : UInt32 :=
  let xi : Int := x.toInt
  let r : Int := xi % (q : Int)
  let rPos : Int := if r < 0 then r + (q : Int) else r
  UInt32.ofNat rPos.toNat

/-- Lift canonical residue `v ∈ [0, q - 1]` to centered `Int32 ∈ [-6144, 6144]`. -/
@[inline] def modQToCentered (v : UInt32) : Int32 :=
  if v.toNat > qHalf then Int32.ofInt ((v.toNat : Int) - (q : Int))
  else Int32.ofInt (v.toNat : Int)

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

/-! ## 5. Secret Basis, Public Key Derivation & Signing -/

/-- NTRU secret key basis `(f, g, F, G)` satisfying `f*G - g*F = q mod (X^n + 1)`. -/
structure SecretBasis where
  params : Params
  f      : Array Int32
  g      : Array Int32
  F      : Array Int32
  G      : Array Int32
  deriving BEq, DecidableEq, Inhabited

/-- Exact schoolbook negacyclic multiplication over `ℤ[X] / (X^n + 1)` (for NTRU key validation). -/
def polyMulNegacyclicInt (a b : Array Int32) : Array Int :=
  let n := a.size
  Id.run do
    let mut out : Array Int := Array.replicate n 0
    for i in [0:n] do
      let ai : Int := (if h : i < a.size then a[i]'h else 0).toInt
      if ai != 0 then
        for j in [0:n] do
          let bj : Int := (if h : j < b.size then b[j]'h else 0).toInt
          let k := i + j
          if k < n then
            let cur := if h : k < out.size then out[k]'h else 0
            out := out.set! k (cur + ai * bj)
          else
            let idx := k - n
            let cur := if h : idx < out.size then out[idx]'h else 0
            out := out.set! idx (cur - ai * bj)
    return out

/-- Verify that `sk` is a valid NTRU basis:
    - exact lengths `f.size = g.size = F.size = G.size = p.n`,
    - `f` is invertible in `ℤ_q[X] / (X^n + 1)` (all NTT slots nonzero),
    - exact integer NTRU equation `f * G - g * F = q` in `ℤ[X] / (X^n + 1)`. -/
def checkNtruBasis (sk : SecretBasis) : Bool :=
  let n := sk.params.n
  if sk.f.size != n || sk.g.size != n || sk.F.size != n || sk.G.size != n then false
  else
    let fNtt := ntt sk.params.logn (polyToModQ sk.f)
    if !(fNtt.all (fun c => c != 0)) then false
    else
      let fG := polyMulNegacyclicInt sk.f sk.G
      let gF := polyMulNegacyclicInt sk.g sk.F
      Id.run do
        let mut ok := true
        for i in [0:n] do
          let lhs := (if h : i < fG.size then fG[i]'h else 0) -
                     (if h : i < gF.size then gF[i]'h else 0)
          let expected : Int := if i == 0 then (q : Int) else 0
          if lhs != expected then ok := false
        return ok

/-- Derive canonical encoded public key `pk = pkEncode(g * f^{-1} mod q)` from `SecretBasis`. -/
def publicKeyFromBasis (sk : SecretBasis) : Option ByteArray :=
  let n := sk.params.n
  if sk.f.size != n || sk.g.size != n then none
  else
    let fNtt := ntt sk.params.logn (polyToModQ sk.f)
    if !(fNtt.all (fun c => c != 0)) then none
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

/-- Signing rejection loop (samples `(z0, z1)`, computes short `(s1, s2)`, checks `‖s‖² ≤ β²`,
    and compresses `s2` into exact `sigMax` bytes). -/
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
    if normSqPair s1 s2 ≤ p.betaSq then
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

private theorem int32ToModQ_lt (x : Int32) : (int32ToModQ x).toNat < q := by
  unfold int32ToModQ
  dsimp only
  have hq : (q : Int) = 12289 := rfl
  have hqpos : (0 : Int) < (q : Int) := by decide
  have hr_ge : 0 ≤ x.toInt % (q : Int) := Int.emod_nonneg x.toInt (by decide)
  have hr_lt : x.toInt % (q : Int) < (q : Int) := Int.emod_lt_of_pos x.toInt hqpos
  have hnotlt : ¬ x.toInt % (q : Int) < 0 := by omega
  rw [ite_eq_right hnotlt]
  have htoNat : (x.toInt % (q : Int)).toNat < q := by omega
  simp only [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans htoNat (by decide))]
  exact htoNat

private theorem int32ToModQ_modQToCentered (v : UInt32) (hv : v.toNat < q) :
    int32ToModQ (modQToCentered v) = v := by
  unfold int32ToModQ modQToCentered
  have hq : q = 12289 := rfl
  have hqh : qHalf = 6144 := rfl
  have hsz : (Int32.size : Int) = 4294967296 := rfl
  dsimp only
  by_cases hgt : v.toNat > qHalf
  · rw [ite_eq_left hgt]
    have htoI : (Int32.ofInt ((v.toNat : Int) - (q : Int))).toInt = (v.toNat : Int) - (q : Int) := by
      rw [Int32.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [htoI]
    have hmod : ((v.toNat : Int) - (q : Int)) % (q : Int) = (v.toNat : Int) := by
      have h1 : (v.toNat : Int) - (q : Int) = (v.toNat : Int) + (q : Int) * (-1) := by omega
      rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    have hnotlt : ¬ (v.toNat : Int) < 0 := by omega
    rw [ite_eq_right hnotlt]
    apply UInt32.toNat_inj.mp
    simp only [Int.toNat_natCast, UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))
  · rw [ite_eq_right hgt]
    have htoI : (Int32.ofInt (v.toNat : Int)).toInt = (v.toNat : Int) := by
      rw [Int32.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [htoI]
    have hmod : (v.toNat : Int) % (q : Int) = (v.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hnotlt : ¬ (v.toNat : Int) < 0 := by omega
    rw [ite_eq_right hnotlt]
    apply UInt32.toNat_inj.mp
    simp only [Int.toNat_natCast, UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))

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
