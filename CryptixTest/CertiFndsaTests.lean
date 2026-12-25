import Cryptix.CertiFNDSA

/-!
# Cryptix.CertiFNDSA (NIST FIPS 206 / Falcon) Executable Tests & Axiom Audit

Comprehensive `#guard` checks (executed during `lake build --wfail CryptixTest.CertiFndsaTests`)
plus executable `main` runner covering:
* `SoftF64`: pure-`UInt64`, zero-hardware-FP IEEE-754 binary64 arithmetic (`add`, `sub`,
  `mul`, `div`, `sqrt`, `neg`, `abs`, `lt`, `ofInt64`, `floorInt64`, `rintInt64`), subnormals,
  ties-to-even rounding, signed zeros, and `fprExpmP63` Chebyshev-minimax precision.
* `Ntt`: `q = 12289` negacyclic NTT / INTT round-trips across `n = 16, 512, 1024`,
  `invModQ`, and `polyMulModQ` parity against schoolbook negacyclic multiplication.
* `Fft`: split-complex `SoftF64` `fft`/`ifft`, `splitFFT`/`mergeFFT`, and `polyMulFFT` parity.
* `Codec`: `hashToPoint`, canonical 14-bit `pkEncode`/`pkDecode` (`29 / 897 / 1793 B`),
  Golomb-Rice `compEncode`/`compDecode`, and negative controls (non-canonical `≥ 12289`,
  `-0` encoding, non-zero trailing padding bits, truncated streams, out-of-range coeffs).
* Full `sign → verify` round-trip & negative controls on verified NTRU bases
  (`f * G - g * F = 12289 mod (X^n + 1)`) for BOTH `fndsa16` (`n = 16`) AND
  real `Falcon-512` (`n = 512`), plus `Falcon-1024` (`n = 1024`) codec/NTT/verifier checks.
* `#print axioms` audit verifying strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace CryptixTest.CertiFndsaTests

open Cryptix.CertiFNDSA
open Cryptix.CertiFNDSA.SoftF64
open Cryptix.CertiFNDSA.Ntt
open Cryptix.CertiFNDSA.Fft
open Cryptix.CertiFNDSA.Codec
open Cryptix.CertiFNDSA.Core

private def mkSeqBytes (start len : Nat) : ByteArray :=
  ByteArray.mk <| (List.range len).toArray.map (fun i => ((start + i) % 256).toUInt8)

private def flipByte (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx]'h ^^^ mask) h else bs

private def mkCanonPoly (n seed : Nat) : Poly :=
  Array.ofFn (n := n) fun i => UInt32.ofNat ((seed * 131 + i.val * 977 + 17) % q)

private def absDiffU64 (a b : UInt64) : UInt64 :=
  if a ≥ b then a - b else b - a

/-! ## 1. `SoftF64` Arithmetic, IEEE-754 Corner Cases & `fprExpmP63` Precision -/

section SoftF64Tests

private def minSub : SoftF64 := ofBits 0x0000000000000001 -- 2^-1074
private def maxSub : SoftF64 := ofBits 0x000fffffffffffff -- (2^52 - 1) * 2^-1074
private def minNor : SoftF64 := ofBits 0x0010000000000000 -- 2^-1022
private def eps53  : SoftF64 := ofBits 0x3ca0000000000000 -- 2^-53
private def oneP1  : SoftF64 := ofBits 0x3ff0000000000001 -- 1 + 2^-52
private def oneP2  : SoftF64 := ofBits 0x3ff0000000000002 -- 1 + 2^-51
private def qtrC   : SoftF64 := ofBits 0x3fd0000000000000 -- 0.25

-- Subnormals & gradual underflow
#guard add maxSub minSub == minNor
#guard sub minNor minSub == maxSub
#guard mul minNor halfC == ofBits 0x0008000000000000
#guard add minSub minSub == ofBits 0x0000000000000002
#guard sqrt minNor == ofBits 0x2000000000000000 -- sqrt(2^-1022) = 2^-511

-- Ties-to-even rounding
#guard add one eps53 == one
#guard add oneP1 eps53 == oneP2
#guard add one (mul (ofInt64 3) eps53) == oneP2

-- Signed zeros & sign ops
#guard add zero negZero == zero
#guard add negZero zero == zero
#guard add negZero negZero == negZero
#guard sub zero zero == zero
#guard mul negZero one == negZero
#guard mul negZero negOne == zero
#guard neg zero == negZero
#guard abs negZero == zero
#guard !lt zero negZero && !lt negZero zero
#guard lt negOne zero && lt zero one && !lt one negOne

-- Division & square root exactness / ULP accuracy
#guard div one (ofInt64 3) == ofBits 0x3fd5555555555555
#guard div (ofInt64 1) (ofInt64 7) == ofBits 0x3fc2492492492492
#guard div one (ofInt64 12289) == invQ
#guard sqrt zero == zero
#guard sqrt one == one
#guard sqrt (ofInt64 4) == two
#guard sqrt (ofInt64 9) == ofInt64 3
#guard sqrt qtrC == halfC
#guard sqrt two == ofBits 0x3ff6a09e667f3bcd

-- Integer conversions: `ofInt64`, `floorInt64`, `rintInt64`
#guard floorInt64 (ofInt64 0) == 0
#guard floorInt64 (ofInt64 123456789) == 123456789
#guard floorInt64 (ofInt64 (-123456789)) == -123456789
#guard floorInt64 (div (ofInt64 7) two) == 3
#guard floorInt64 (div (ofInt64 (-7)) two) == -4
#guard floorInt64 (neg minSub) == -1
#guard rintInt64 (div (ofInt64 3) two) == 2
#guard rintInt64 (div (ofInt64 5) two) == 2
#guard rintInt64 (div (ofInt64 (-3)) two) == -2
#guard rintInt64 (div (ofInt64 (-5)) two) == -2
#guard rintInt64 (ofInt64 1099511627776) == 1099511627776 -- 2^40
#guard rintInt64 (ofInt64 (-1099511627776)) == -1099511627776

-- `fprExpmP63` Chebyshev-minimax precision across `[0, ln 2)` and `ccs ∈ (0, 1]`
#guard fprExpmP63 zero one == 0x7fffffffffffffff
#guard fprExpmP63 zero halfC == 0x3fffffffffffffff
#guard absDiffU64 (fprExpmP63 halfC one) 0x4da2cbf1be5827f9 ≤ 2
#guard absDiffU64 (fprExpmP63 halfC halfC) 0x26d165f8df2c13fc ≤ 2
#guard absDiffU64 (fprExpmP63 ln2 one) 0x4000000000000000 ≤ 512
-- Multiplicative identity: `exp(-0.25)^2 ≈ exp(-0.5)` within 4 ULPs
#guard
  let y25 := fprExpmP63 qtrC one
  let y50 := fprExpmP63 halfC one
  let sq  := mul64Hi63 y25 y25
  absDiffU64 sq y50 ≤ 4
-- Scaled by `sigmaMin512 / sigmaMax`
#guard
  let ccs := div (ofBits falcon512.sigmaMinBits) (ofBits 0x3ffd20c49ba5e354) -- σ_min / 1.8205
  let y1 := fprExpmP63 halfC ccs
  let y2 := mul64Hi63 (fprExpmP63 halfC one) (truncUInt64 (mul ccs twoPow63))
  absDiffU64 y1 y2 ≤ 4

-- Pass-2 P0-2.A regression: `berExp` `0⁻` discontinuity check (`x = -1e-16` and `-ε ∈ (-ln 2, 0)`).
-- Must yield full `1.0 * ccs` (identical to `x = 0.0`), NOT `0.5 * ccs`!
private def neg1e16 : SoftF64 := ofBits 0xbc9cd2b297d889bc -- -1e-16
private def pos1e16 : SoftF64 := ofBits 0x3c9cd2b297d889bc -- +1e-16

#guard berExpThreshold neg1e16 one == berExpThreshold zero one
#guard berExpThreshold neg1e16 halfC == berExpThreshold zero halfC
#guard berExpThreshold (neg eps53) one == berExpThreshold zero one
#guard berExpThreshold (neg minSub) one == berExpThreshold zero one
#guard berExpThreshold negZero one == berExpThreshold zero one
#guard berExpThreshold (neg halfC) one == berExpThreshold zero one
#guard berExpThreshold zero one == 0xfffffffffffffffd
#guard berExpThreshold zero halfC == 0x7ffffffffffffffd
#guard berExpThreshold (ofInt64 64) one == 0
#guard berExpThreshold (ofInt64 1000) one == 0
-- Continuous across `0`: `berExpThreshold(+1e-16)` and `berExpThreshold(-1e-16)` differ by `< 4096` ULPs out of `2^64`
#guard absDiffU64 (berExpThreshold pos1e16 one) (berExpThreshold neg1e16 one) ≤ 4096
-- Direct PRNG trial regression: `berExp(-1e-16, 1.0)` accepts 100/100 (NOT ~50/100!) and
-- `berExp(-1e-16, ccs)` matches `berExp(0.0, ccs)` bit-for-bit on every trial!
#guard
  Id.run do
    let mut prngNeg1 := Shake256Prng.init "berExp-0minus-reg-1".toUTF8
    let mut prngZero1 := Shake256Prng.init "berExp-0minus-reg-1".toUTF8
    let mut prngNegHalf := Shake256Prng.init "berExp-0minus-reg-half".toUTF8
    let mut prngZeroHalf := Shake256Prng.init "berExp-0minus-reg-half".toUTF8
    let mut accOne := 0
    let mut matchAll := true
    for _ in [0:100] do
      let (bN1, pN1) := berExp neg1e16 one prngNeg1
      let (bZ1, pZ1) := berExp zero one prngZero1
      let (bNH, pNH) := berExp neg1e16 halfC prngNegHalf
      let (bZH, pZH) := berExp zero halfC prngZeroHalf
      if bN1 then accOne := accOne + 1
      if bN1 != bZ1 || bNH != bZH then matchAll := false
      prngNeg1 := pN1; prngZero1 := pZ1
      prngNegHalf := pNH; prngZeroHalf := pZH
    return accOne == 100 && matchAll

-- Pass-2 P0-2.A regression: branchless `int32ToModQ` & `modQToCentered` exactness
#guard
  let samples : Array Int32 := #[
    0, 1, -1, 127, -127, 2047, -2047, 2048, -2048, 6144, -6144, 6145, -6145,
    12288, -12288, 12289, -12289, 24578, -24578, 123456789, -123456789,
    2147483647, -2147483648
  ]
  samples.all fun x =>
    let expected := (x.toInt % (q : Int)).toNat
    (int32ToModQ x).toNat == expected && (barrettReduce32 x.toUInt32).toNat == x.toUInt32.toNat % q

-- Exhaustive `modQToCentered` / `int32ToModQ` round-trip over all `v ∈ [0, 12288]`
#guard
  Id.run do
    for v in [0:q] do
      let vu := UInt32.ofNat v
      if int32ToModQ (modQToCentered vu) != vu then return false
    return true

-- Pass-2 P0-2.A regression: branchless `compCanEncodeCt` exact boundary parity with `compEncode`
#guard
  let z16 : Array Int32 := Array.replicate 16 0
  -- 16 zeros take 144 bits = exact 18 bytes
  let exactFit := compCanEncodeCt 16 18 z16 && (compEncode 16 18 z16).isSome
  let oneByteShort := !compCanEncodeCt 16 17 z16 && (compEncode 16 17 z16).isNone
  -- Add 128 to coeff 0 -> 145 bits > 144 bits (18 bytes)
  let oneBitOver := !compCanEncodeCt 16 18 (z16.set! 0 128) && (compEncode 16 18 (z16.set! 0 128)).isNone
  -- Out-of-range ±2048 rejected by pre-check before unary packing
  let outHi := !compCanEncodeCt 16 64 (z16.set! 0 2048) && (compEncode 16 64 (z16.set! 0 2048)).isNone
  let outLo := !compCanEncodeCt 16 64 (z16.set! 0 (-2048)) && (compEncode 16 64 (z16.set! 0 (-2048))).isNone
  -- Extreme valid ±2047 accepted
  let extOk := compCanEncodeCt 16 64 ((z16.set! 0 2047).set! 1 (-2047)) &&
               (compEncode 16 64 ((z16.set! 0 2047).set! 1 (-2047))).isSome
  exactFit && oneByteShort && oneBitOver && outHi && outLo && extOk

end SoftF64Tests

/-! ## 2. Mod-`q` (`q = 12289`) Negacyclic NTT / INTT & Polynomial Multiplication -/

section NttTests

-- NTT/INTT round-trips across `n = 16`, `n = 512`, `n = 1024`
#guard
  let a := mkCanonPoly 16 11
  intt 4 (ntt 4 a) == a
#guard
  let a := mkCanonPoly 512 29
  intt 9 (ntt 9 a) == a
#guard
  let a := mkCanonPoly 1024 43
  intt 10 (ntt 10 a) == a

-- Modular inversion in `ℤ_12289`
#guard #[1, 2, 3, 7, 128, 6144, 6145, 12288].all fun (x : UInt32) =>
  mulModQ x (invModQ x) == 1

-- Schoolbook negacyclic multiplication parity mod `12289` for `n = 16` and `n = 512`
private def schoolbookMulModQ (a b : Poly) : Poly :=
  let aI := a.map (fun x => Int32.ofInt x.toNat)
  let bI := b.map (fun x => Int32.ofInt x.toNat)
  let prod := polyMulNegacyclicInt aI bI
  prod.map fun v =>
    let r := v % (q : Int)
    let rPos := if r < 0 then r + (q : Int) else r
    UInt32.ofNat rPos.toNat

#guard
  let a := mkCanonPoly 16 3
  let b := mkCanonPoly 16 7
  polyMulModQ 4 a b == schoolbookMulModQ a b

#guard
  let a := mkCanonPoly 512 5
  let b := mkCanonPoly 512 13
  polyMulModQ 9 a b == schoolbookMulModQ a b

end NttTests

/-! ## 3. Complex `SoftF64` FFT, `splitFFT`/`mergeFFT` & `polyMulFFT` -/

section FftTests

private def smallIntPoly16 (seed : Int) : Array Int32 :=
  Array.ofFn (n := 16) fun i =>
    Int32.ofInt (((seed * 17 + (i.val : Int) * 23) % 61) - 30)

#guard
  let a := smallIntPoly16 1
  let aHat := fft 4 (polyOfInt32 a)
  let recov := (ifft 4 aHat).map (fun v => (rintInt64 v).toInt32)
  recov == a

#guard
  let a := smallIntPoly16 2
  let aHat := fft 4 (polyOfInt32 a)
  let (f0, f1) := splitFFT 4 aHat
  let merged := mergeFFT 4 f0 f1
  let recov := (ifft 4 merged).map (fun v => (rintInt64 v).toInt32)
  recov == a

#guard
  let a := smallIntPoly16 3
  let b := smallIntPoly16 5
  let prodFFT := (ifft 4 (polyMulFFT 4 (fft 4 (polyOfInt32 a)) (fft 4 (polyOfInt32 b)))).map
    (fun v => (rintInt64 v).toInt)
  let prodExact := polyMulNegacyclicInt a b
  prodFFT == prodExact

end FftTests

/-! ## 4. Codec: `hashToPoint`, `pkEncode`/`pkDecode`, `compEncode`/`compDecode` & Negative Controls -/

section CodecTests

-- `hashToPoint` determinism, canonical range `< 12289`, and nonce/message sensitivity
#guard
  let nonce := mkSeqBytes 0x10 40
  let msg   := "CertiFNDSA hashToPoint test".toUTF8
  let c16   := hashToPoint 16 nonce msg
  let c512  := hashToPoint 512 nonce msg
  let c1024 := hashToPoint 1024 nonce msg
  c16.size == 16 && c512.size == 512 && c1024.size == 1024 &&
  c16.all (fun x => x.toNat < q) &&
  c512.all (fun x => x.toNat < q) &&
  c1024.all (fun x => x.toNat < q) &&
  c16 == hashToPoint 16 nonce msg &&
  c16 != hashToPoint 16 (flipByte nonce 0) msg &&
  c16 != hashToPoint 16 nonce (flipByte msg 0)

-- `pkEncode`/`pkDecode` round-trips & exact sizes for `16 / 512 / 1024`
#guard
  let h16 := mkCanonPoly 16 1
  let pk16 := pkEncode fndsa16 h16
  pk16.size == 29 && pkDecode fndsa16 pk16 == some h16

#guard
  let h512 := mkCanonPoly 512 2
  let pk512 := pkEncode falcon512 h512
  pk512.size == 897 && pkDecode falcon512 pk512 == some h512

#guard
  let h1024 := mkCanonPoly 1024 3
  let pk1024 := pkEncode falcon1024 h1024
  pk1024.size == 1793 && pkDecode falcon1024 pk1024 == some h1024

-- `pkDecode` negative controls: bad header, bad length, non-canonical `12289` and `16383`
#guard
  let h16 := mkCanonPoly 16 4
  let pk16 := pkEncode fndsa16 h16
  let badHdr := flipByte pk16 0 0x01
  let badLen := pk16.extract 0 28
  let pkNonCanon1 := pkEncode fndsa16 (h16.set! 0 (UInt32.ofNat q))
  let pkNonCanon2 := pkEncode fndsa16 (h16.set! 3 (UInt32.ofNat 16383))
  (pkDecode fndsa16 badHdr).isNone &&
  (pkDecode fndsa16 badLen).isNone &&
  (pkDecode fndsa16 pkNonCanon1).isNone &&
  (pkDecode fndsa16 pkNonCanon2).isNone

-- `compEncode`/`compDecode` round-trip including extreme bounded values `±2047`
#guard
  let v16 : Array Int32 := #[0, 1, -1, 127, -127, 128, -128, 255, -255, 512, -512, 1023, -1023, 2047, -2047, 42]
  match compEncode 16 64 v16 with
  | some bs => bs.size == 64 && compDecode 16 64 bs == some v16
  | none => false

-- `compEncode`/`compDecode` round-trips for Falcon-512 & Falcon-1024 sizes
#guard
  let v512 : Array Int32 := Array.ofFn (n := 512) fun i =>
    Int32.ofInt (((i.val * 37 : Int) % 251) - 125)
  match compEncode 512 625 v512 with
  | some bs => bs.size == 625 && compDecode 512 625 bs == some v512
  | none => false

#guard
  let v1024 : Array Int32 := Array.ofFn (n := 1024) fun i =>
    Int32.ofInt (((i.val * 53 : Int) % 251) - 125)
  match compEncode 1024 1239 v1024 with
  | some bs => bs.size == 1239 && compDecode 1024 1239 bs == some v1024
  | none => false

-- `compEncode`/`compDecode` negative controls:
-- out-of-range `±2048`, non-canonical `-0`, non-zero trailing padding bits, truncated stream
#guard
  let z16 : Array Int32 := Array.replicate 16 0
  let overPos := z16.set! 0 2048
  let overNeg := z16.set! 0 (-2048)
  let outOfRangeOk := (compEncode 16 64 overPos).isNone && (compEncode 16 64 overNeg).isNone
  let negZeroBuf :=
    let base := ByteArray.mk (Array.replicate 32 0)
    -- coeff 0 encoded as sign=1, low7=0000000, unary stop=1 -> byte0=0x80, byte1=0x80
    (base.set! 0 0x80).set! 1 0x80
  let negZeroRej := (compDecode 16 32 negZeroBuf).isNone
  let padRej :=
    match compEncode 16 32 z16 with
    | some bs =>
      -- 16 zeros = 144 bits = 18 exact bytes; bytes 18..31 are pure zero padding
      (compDecode 16 32 (flipByte bs 18 0x80)).isNone &&
      (compDecode 16 32 (flipByte bs 31 0x01)).isNone &&
      (compDecode 16 32 (bs.extract 0 17)).isNone
    | none => false
  outOfRangeOk && negZeroRej && padRej

end CodecTests

/-! ## 5. Verified NTRU Secret Bases (`f * G - g * F = 12289 mod (X^n + 1)`) -/

private def b16_f : Array Int32 := #[
  39, 12, -6, 21, 17, 22, -37, -16, 4, 8, 22, -23, 3, 51, 16, 20
]
private def b16_g : Array Int32 := #[
  0, 18, 41, 2, 28, -20, 14, 21, -17, 25, -15, -18, 0, 44, 7, 21
]
private def b16_F : Array Int32 := #[
  -16, 14, 3, 51, 51, -23, 37, 39, -47, 37, -16, -5, 3, -8, 92, 2
]
private def b16_G : Array Int32 := #[
  41, -39, -22, 9, -7, 29, 9, -18, 3, -36, -5, -28, -33, -24, -7, 17
]

private def basis16 : SecretBasis :=
  { params := fndsa16, f := b16_f, g := b16_g, F := b16_F, G := b16_G }

private def b512_f : Array Int32 := #[
  -2, 1, 1, -4, 7, 7, -6, 6, 0, -4, -3, 7, 0, 1, 2, -9,
  5, 3, 4, 5, 4, 4, 2, 6, 1, 0, -1, 0, -1, -4, -8, -4,
  -7, 2, -6, 1, -3, -2, 0, 2, -3, -5, -5, 2, -2, -4, -7, 3,
  3, 1, 4, 1, 0, -4, -2, 13, 2, -1, 3, -4, 8, -3, 2, -1,
  -2, -11, -3, 3, -2, 0, -8, 1, -1, 5, -6, 1, -1, 5, -6, 0,
  -9, -10, -4, -1, 2, 0, -1, 0, -2, -2, -7, -2, 1, -4, 2, 10,
  2, -2, 9, 1, -6, 7, -3, -3, 2, 1, 2, 0, 2, 0, 7, 4,
  1, -6, 1, 0, 6, 3, 3, 3, 2, -7, -2, 5, 0, 2, 1, 0,
  5, 2, 2, -5, -2, 1, 7, -1, -3, -2, 1, 10, -2, -2, 4, -2,
  -2, 2, 1, 4, 2, 4, 0, 3, -4, -6, 2, -3, -1, 3, 4, -4,
  -6, -4, 6, 1, -3, -5, -4, 3, 2, -12, -6, 9, 5, 1, 2, 4,
  9, -6, -6, -2, 0, 0, 4, 2, 5, -3, -1, 7, 0, -4, -6, -3,
  1, -4, 2, -1, -2, -3, -3, 4, 6, -5, 9, 0, -2, -3, -2, 1,
  0, -4, -5, 4, -2, 0, 13, -1, 5, -10, -4, 6, 0, 1, -8, -6,
  6, 1, -1, 4, 5, 0, -1, -9, -1, -14, 3, 7, 5, 1, 4, 2,
  -3, -4, 4, -1, 3, -4, -4, 4, 5, 3, 3, 5, -4, -1, 6, 1,
  -3, 0, 3, 1, -6, 4, 6, -4, -1, 3, 3, 3, 3, -8, -1, -4,
  1, 8, -3, -1, -2, -1, -1, 6, -3, -1, 2, 2, 3, -1, -3, 2,
  3, 1, 3, 1, 0, 9, -6, -2, 5, -3, 2, 0, -2, -6, -2, 1,
  -4, 5, 4, 2, -1, 0, 5, -1, -2, 0, -4, -2, -2, -8, -1, -5,
  -3, -2, 0, -2, -1, 4, -2, 0, -3, -1, 8, -3, -2, 5, -1, 0,
  -6, 0, -11, -5, 7, -3, -4, 0, 1, 2, 2, 4, -5, 1, 4, 2,
  5, 2, 3, 5, 4, -6, 7, -2, 2, 9, 3, 0, -1, -1, 8, 5,
  8, 5, -2, 0, -2, -8, 0, 3, -6, 4, 3, -3, 3, 8, -1, -5,
  -4, -5, 0, 5, -5, 3, -2, 0, -7, -4, 4, -1, 4, 6, -2, 2,
  -1, 2, 2, -2, -6, -1, -1, 2, 2, 4, -7, 6, -3, 3, 3, 0,
  6, -1, 5, -1, 3, 2, 1, -2, -3, 0, -5, 1, 4, 5, 0, 5,
  -1, -7, -3, 0, -1, 4, -1, 10, 3, -8, 5, -1, -1, 0, -3, 4,
  10, 2, 5, -3, 3, 1, 1, 0, 5, 2, 0, 0, -10, 4, -3, 1,
  -1, -1, 3, -14, -2, 0, -2, -2, -1, 3, 5, 3, -1, 0, 7, 4,
  -3, 2, -2, 1, 4, -2, -1, 0, 2, 5, 1, 0, 3, 0, 2, -4,
  -6, -8, 1, 8, -5, -2, -5, -5, -6, 6, 2, 6, 0, 2, 0, 6
]

private def b512_g : Array Int32 := #[
  2, -2, -1, -6, -1, 0, -1, -1, 5, -2, 0, 2, 1, 2, 7, 1,
  -1, -3, 2, 2, 2, 1, -2, 2, -2, 3, -4, 3, -3, -2, 4, 0,
  2, 2, -4, 1, 0, 1, 5, 5, -1, -3, -3, 1, 0, 3, 1, 1,
  -4, 0, -1, -4, 6, -2, 2, 1, -1, 0, -6, -2, 2, -1, 1, 6,
  6, 2, 7, -4, -3, -4, -1, -5, -2, 6, 8, -2, 0, -5, 1, -2,
  4, -4, -6, -5, -10, -1, 0, -4, -6, 3, -6, 8, -5, 3, 1, -2,
  1, -1, -8, -6, -3, -4, 4, -2, 4, 2, 8, -2, -4, 7, 7, 9,
  0, 3, 0, -6, -1, 3, 0, -2, 4, 3, 7, 5, 5, 2, -3, -5,
  3, -3, 6, -8, -2, -3, 2, 3, -1, -1, -1, 0, 4, -1, 1, 8,
  -2, -6, -5, 4, -1, 6, -4, -2, 12, -5, -2, -1, 2, -4, -3, 0,
  -1, 9, -4, -1, 5, -1, -1, -3, -5, -2, 1, 0, 1, -4, 3, 2,
  8, 4, -4, 0, 6, 2, -2, -1, 3, 4, -5, 7, -2, -3, -4, -1,
  3, -3, 5, 5, -1, -3, -3, -1, 2, 0, -6, 0, 2, -6, -2, -6,
  -7, -7, -1, 6, 0, -5, 3, 1, -5, -9, 5, -1, -1, 3, 4, 2,
  -4, -2, 3, -7, 1, 5, -5, 12, 6, 2, 3, -1, -7, 7, 2, -1,
  -1, -9, 6, -3, -5, -3, 0, 2, -1, 4, 3, -3, -1, 9, 6, -1,
  4, 5, -1, -1, -2, -7, 0, 5, 0, 4, -7, 4, 2, 2, -2, -1,
  -2, -4, 0, -6, -1, -10, -2, -1, -1, 1, 2, 4, -3, 0, 3, 2,
  6, 0, -2, 1, -4, -1, 0, -4, 4, -2, 4, 6, -1, 3, 7, 4,
  -8, -2, 1, 5, 2, -7, -3, 4, 2, 1, 10, 4, 0, -2, -2, 0,
  -5, 3, 1, -4, 3, -2, -3, -1, 0, 8, 4, 1, 1, 2, -2, -1,
  0, 0, -2, -8, 7, 0, -4, 1, -6, 8, 1, 3, -2, -2, 2, 4,
  1, -5, 0, 0, 1, 2, -3, -3, 1, 0, 0, -3, 0, 2, -5, 6,
  -6, -1, -2, 1, 1, 1, 1, -6, 8, -3, 4, -5, -4, -1, 0, 0,
  -2, -1, -1, -3, -2, -5, 0, -1, 2, -1, -4, -1, 5, 2, -4, -2,
  -3, 2, 0, -4, -4, -2, -6, -3, -4, -5, 1, 0, -3, 3, 1, -4,
  -1, -4, 0, -1, 0, -7, -10, 3, 5, 7, 1, -4, -1, 1, -3, 0,
  0, -1, 5, -1, -5, -2, -1, 1, 9, -3, 3, 2, 0, -2, 3, 0,
  -5, 3, 5, 4, 5, -2, -8, -6, -3, 0, 0, 4, -2, 2, -4, 0,
  6, -1, 1, -3, -4, -1, -5, -4, -5, 6, 1, 6, 3, 9, 3, -4,
  3, -2, 4, -4, -2, 0, 4, 1, 4, -3, 0, -4, -3, 6, -1, 3,
  -3, -3, 0, 1, -4, -2, 2, 1, -6, -1, -3, -2, -8, -8, 4, -3
]

private def b512_F : Array Int32 := #[
  23, -40, 25, -41, -2, -12, -45, -63, -8, 23, 1, -13, 56, -8, -40, 32,
  -3, -16, -21, -8, -1, 17, 13, 39, 41, 14, -41, -67, -1, 10, -28, -21,
  -19, 3, 30, 3, 18, 18, -13, -13, 12, 0, -22, 2, -31, 8, -37, -33,
  2, -11, -1, -16, 45, 83, -56, 12, 32, -2, 2, 18, 19, 23, -13, 49,
  -2, 9, 1, 36, 28, 34, -38, -10, 51, -3, 35, -5, -26, -11, 28, 33,
  -25, -56, -70, -1, -32, 3, -46, -5, -27, -3, 40, 16, -24, 39, -66, -22,
  25, -6, -3, -9, 49, 19, -26, -8, -14, -16, 57, 26, -7, 31, -13, -20,
  -11, -13, -48, -35, -8, -17, -46, -16, -9, -16, -27, -74, -24, -37, 8, -14,
  -20, -37, -13, 29, -18, -29, 1, 41, 19, -20, 7, 17, -7, 38, 55, 7,
  17, -16, 2, 5, -22, 53, 0, 1, -11, -49, 30, 12, -15, -20, -14, -11,
  -48, 19, -6, 20, 28, 20, -26, 9, 17, 42, 13, 58, 37, -47, -1, -5,
  46, -21, -9, 20, -45, -15, 2, 26, 20, -10, -32, 35, 25, -26, -46, -51,
  -11, -27, -58, -45, -11, -5, 20, 7, -23, -9, -19, 59, 20, 43, 39, -42,
  -8, -14, -62, 35, 7, -12, -29, 10, 78, 42, -16, -20, -46, -4, -12, -18,
  14, -25, 12, -14, -17, -33, -31, 28, -46, -20, -25, 4, 41, 23, -10, -30,
  51, -60, -32, -8, -26, 13, -10, 30, 25, 16, 56, 7, 12, -12, 0, 35,
  61, -19, -50, 6, 44, -49, 17, -4, -46, 31, 16, 3, -11, -44, 12, -11,
  -18, 13, -29, 29, -21, -6, 3, -2, -4, -23, 25, 19, -3, 19, -47, 43,
  35, 12, 58, 15, 3, 28, 43, -4, -15, -22, -17, -27, -44, -16, 64, 37,
  -18, 4, -11, -19, 18, -58, -16, -38, -33, 31, 6, -24, -7, -20, -12, 26,
  -50, -24, 32, -4, 31, 24, -37, 22, 28, -35, 10, -14, 31, 27, -14, -4,
  30, 28, -13, -20, 19, 9, 10, 21, -20, 4, -82, -25, -6, 6, 12, 13,
  -28, -29, -3, -15, 33, -56, -38, 15, 58, -31, -11, 19, 56, -39, 14, 3,
  -17, 20, 20, -11, -15, 1, -8, -2, -12, -44, 32, -9, 7, 16, 28, 19,
  -7, -7, -5, -17, -23, -17, -8, -13, 13, 1, 25, 9, 21, -8, 12, 73,
  4, 24, 53, 36, 48, 3, -2, -33, -12, -51, 30, 71, -18, 8, -13, 51,
  27, -21, 5, 52, -44, -10, -35, -11, -69, -80, -24, 23, -56, -10, 22, 20,
  -31, -40, 35, 21, -47, -59, -31, 34, -16, -3, 27, 19, -14, 18, 24, 4,
  -15, 28, -3, 29, -22, 21, -47, -20, -15, -14, 6, -3, -15, 34, 19, -7,
  -28, -35, 6, 11, 18, 4, -21, 7, -20, -27, -6, 13, 21, 29, 27, -37,
  26, -1, 41, 38, -19, 24, -20, 19, -3, -12, 2, -7, -16, -18, 11, 18,
  -52, 5, 17, -24, -27, 9, -9, -11, -33, 6, 53, -1, -4, -8, 31, -1
]

private def b512_G : Array Int32 := #[
  22, 6, 13, -17, -46, 22, -35, -34, 38, 4, -11, -21, 9, 28, -1, -15,
  16, -16, 8, -9, 6, -11, -33, -4, 12, 10, 3, -18, 17, 20, 2, 27,
  -18, 17, -6, 11, 16, 34, 15, -12, -15, 28, 0, 5, 5, -41, 24, 42,
  -6, 12, -18, -6, -6, 16, -13, 9, -11, -23, 12, 2, 4, 11, 10, 6,
  -21, -10, -3, 2, -9, 34, 10, -15, -27, 15, 23, -10, -16, 5, -5, 1,
  37, -24, -23, -19, -29, 15, -5, 6, 17, -20, 36, 7, -9, 1, 14, -56,
  22, 31, 9, -7, -7, -18, -16, 41, -3, 36, -20, 42, 73, 6, -20, 15,
  21, -46, -13, -18, 14, 13, -12, -9, -10, -12, -19, 29, 7, 11, -9, 1,
  -6, -27, -44, -30, -20, -45, -9, 15, 1, -35, 24, 46, -3, 15, 20, 13,
  35, -18, -12, 1, -16, 27, 30, 15, 1, 49, 29, -5, 11, 21, 42, 11,
  -19, 10, -22, -18, 54, -22, -12, -22, 25, 35, -26, 8, 30, 77, 27, 19,
  -1, 18, -22, -16, 10, 6, -9, -6, 4, -41, -25, 26, 39, 30, -15, 2,
  46, -7, 3, -29, -40, -36, -16, -2, 23, 5, -49, -35, -29, 18, 1, 9,
  -20, -5, 22, 39, 2, -51, 7, -16, 15, 2, 41, -9, 10, 12, 19, 64,
  2, 69, 85, 50, -20, -16, 11, 6, -29, -64, 5, 34, 4, -19, -15, -45,
  13, 31, -6, 30, -55, -31, -59, -25, -38, -24, 1, 5, 21, -28, 46, 24,
  -15, -34, 31, 21, 10, 1, 30, 14, -24, -8, 17, 9, 19, 20, 14, 46,
  7, 36, -12, -6, -20, -25, -3, 0, -45, 24, 2, 2, -5, 17, 42, 18,
  19, 32, 26, -12, -19, 11, -29, -5, -37, 30, 21, -19, 50, 50, 40, 20,
  1, -2, -4, -48, 1, 56, -63, -11, -32, -14, -22, -54, 8, 15, -18, 16,
  19, -48, -33, -19, -31, -33, -26, -20, 2, -22, -15, 18, 29, -46, 12, 29,
  -14, 62, 3, 1, 24, -24, 6, 24, -10, -7, -6, 0, -10, 17, -53, 26,
  23, -42, -25, -2, 2, 32, -43, -4, -42, -54, -16, 8, 14, 3, -20, -3,
  40, 41, 15, -14, 6, -28, 18, 11, 47, -17, 14, 32, 33, 51, -12, 28,
  -5, -28, -10, 34, -4, -26, 0, 26, -46, -16, 14, -19, -4, 28, -6, 31,
  4, -6, 7, -55, -13, -14, 28, 61, 34, -19, 15, 17, -17, -14, -3, 30,
  -16, -2, 0, 13, 51, -17, 11, -10, -11, -18, -7, -8, -14, 9, 18, -9,
  4, 24, -17, 0, -9, -10, 12, -8, 4, 9, -13, -5, -8, 41, 12, 4,
  40, 41, -19, 6, -4, -8, -17, 2, -14, -12, -26, -15, -3, 0, -38, -37,
  13, 53, 35, -16, -25, 4, -41, -36, -36, -37, 2, 7, 40, 15, 31, 20,
  27, 9, 29, -27, -7, 30, 22, 43, 21, -10, 49, -13, -22, 0, -1, 15,
  19, -7, 20, -10, -29, 12, 25, 24, 3, 19, 8, 41, -27, -26, -2, -5
]

private def basis512 : SecretBasis :=
  { params := falcon512, f := b512_f, g := b512_g, F := b512_F, G := b512_G }

/-! ## 6. Full Sign → Verify Round-Trip & Negative Controls (`fndsa16` & `Falcon-512`) -/

/-- Run full basis check, key derivation, deterministic signing, verification, and
    all negative controls (flipped msg, flipped nonce, flipped sig body, wrong pk,
    oversized norm `> β²`, non-canonical compression padding, wrong header) for `sk`. -/
private def runFullSignVerifySuite (sk : SecretBasis) (tag : UInt8) : Bool :=
  let p := sk.params
  if !validateBasis sk then false
  else
    match derivePublicKey sk with
    | none => false
    | some pk =>
      if pk.size != p.pkSize then false
      else
        let ek     := expandKey sk
        let msg    := "NIST FIPS 206 CertiFNDSA test message".toUTF8
        let nonce1 := mkSeqBytes tag.toNat 40
        let nonce2 := mkSeqBytes (tag.toNat + 0x40) 40
        let seed1  := mkSeqBytes (tag.toNat + 0x11) 48
        let seed2  := mkSeqBytes (tag.toNat + 0x22) 48
        match signWithExpandedKey ek msg nonce1 seed1,
              signWithExpandedKey ek msg nonce1 seed1,
              signWithExpandedKey ek msg nonce2 seed2 with
        | some sig1, some sig1Dup, some sig2 =>
          let sizesOk  := sig1.size == p.sigMax && sig2.size == p.sigMax
          let detOk    := sig1 == sig1Dup && sig1 != sig2
          let verOk    := Core.verify p pk msg sig1 && Core.verify p pk msg sig2
          -- Negative control 1: flipped message byte
          let rejMsg   := !Core.verify p pk (flipByte msg 0 0x01) sig1
          -- Negative control 2: flipped nonce byte
          let rejNonce := !Core.verify p pk msg (flipByte sig1 1 0x01)
          -- Negative control 3: flipped compressed signature byte
          let rejSig   := !Core.verify p pk msg (flipByte sig1 (1 + nonceSize + 3) 0x04)
          -- Negative control 4: wrong canonical public key (coeff 0 incremented mod q)
          let rejPk    :=
            match pkDecode p pk with
            | some h =>
              let hWrong := h.set! 0 (addModQ (Poly.coeff h 0) 1)
              let pkWrong := pkEncode p hWrong
              !Core.verify p pkWrong msg sig1
            | none => false
          -- Negative control 5: wrong signature header byte
          let rejHdr   := !Core.verify p pk msg (flipByte sig1 0 0x01)
          -- Negative control 6: valid Golomb-Rice encoding with oversized norm `‖s2‖² > β²`
          let rejNorm  :=
            -- Set enough coeffs to `1000` so `‖s2‖² > p.betaSq` while staying `≤ 2047` & compressible
            let numBig := if p.n == 16 then 1 else 36
            let s2Big : Array Int32 := Array.ofFn (n := p.n) fun i =>
              if i.val < numBig then 1000 else 0
            match sigEncode p nonce1 s2Big with
            | some badNormSig =>
              -- Must decode cleanly as a Golomb-Rice vector, yet fail `verify` on `> β²`!
              (sigDecode p badNormSig).isSome && !Core.verify p pk msg badNormSig
            | none => false
          -- Negative control 7: non-canonical trailing compression padding bit set to `1`
          let rejPad   :=
            let lastIdx := sig1.size - 1
            let lastIsZero := (if h : lastIdx < sig1.size then sig1[lastIdx]'h else 1) == 0
            let badPadSig := flipByte sig1 lastIdx 0x01
            lastIsZero && (sigDecode p badPadSig).isNone && !Core.verify p pk msg badPadSig
          sizesOk && detOk && verOk && rejMsg && rejNonce && rejSig &&
          rejPk && rejHdr && rejNorm && rejPad
        | _, _, _ => false

-- Build-time `#guard`: full `fndsa16` (`n = 16`) round-trip + all 7 negative controls
#guard runFullSignVerifySuite basis16 0x31

-- Build-time `#guard`: convenience wrappers `signBasis` + `verify16`
#guard
  match derivePublicKey basis16,
        signBasis basis16 "hello fndsa16".toUTF8 (mkSeqBytes 0x55 40) (mkSeqBytes 0x77 48) with
  | some pk, some sig => verify16 pk "hello fndsa16".toUTF8 sig
  | _, _ => false

-- Build-time `#guard`: real `Falcon-512` (`n = 512`) NTRU basis validation, public-key
-- derivation (`897 B`), `SoftF64` `ffLDL` + `ffSampling` signing (`666 B`), integer-only
-- NTT `verify512`, and all 7 negative controls!
#guard runFullSignVerifySuite basis512 0xA5

-- `Falcon-1024` (`n = 1024`) parameter, codec, and verifier negative-control checks
#guard
  let h1024 := mkCanonPoly 1024 99
  let pk1024 := pkEncode falcon1024 h1024
  let nonce := mkSeqBytes 0x22 40
  let s2Big : Array Int32 := Array.ofFn (n := 1024) fun i => if i.val < 72 then 1000 else 0
  match sigEncode falcon1024 nonce s2Big with
  | some badSig =>
    pk1024.size == 1793 &&
    badSig.size == 1280 &&
    (sigDecode falcon1024 badSig).isSome &&
    !verify1024 pk1024 "falcon-1024 norm test".toUTF8 badSig &&
    !verify1024 pk1024 "falcon-1024 pad test".toUTF8 (flipByte badSig (badSig.size - 1) 0x01)
  | none => false

/-! ## 7. Formal Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms Cryptix.CertiFNDSA.fndsa16_params
#print axioms Cryptix.CertiFNDSA.falcon512_params
#print axioms Cryptix.CertiFNDSA.falcon1024_params
#print axioms Cryptix.CertiFNDSA.SoftF64.mul64_toNat
#print axioms Cryptix.CertiFNDSA.SoftF64.mul64_comm
#print axioms Cryptix.CertiFNDSA.SoftF64.neg_neg
#print axioms Cryptix.CertiFNDSA.SoftF64.abs_neg
#print axioms Cryptix.CertiFNDSA.SoftF64.abs_idem
#print axioms Cryptix.CertiFNDSA.SoftF64.add_comm
#print axioms Cryptix.CertiFNDSA.SoftF64.mul_comm
#print axioms Cryptix.CertiFNDSA.Ntt.barrettReduce_modEq
#print axioms Cryptix.CertiFNDSA.Ntt.barrettReduce_lt
#print axioms Cryptix.CertiFNDSA.Ntt.mulModQ_eq_mod
#print axioms Cryptix.CertiFNDSA.Ntt.ntt_intt_roundtrip
#print axioms Cryptix.CertiFNDSA.Ntt.polyAdd_polySub
#print axioms Cryptix.CertiFNDSA.Codec.hashToPoint_canon
#print axioms Cryptix.CertiFNDSA.Codec.pkEncode_size
#print axioms Cryptix.CertiFNDSA.Codec.pkDecode_pkEncode
#print axioms Cryptix.CertiFNDSA.Codec.compEncode_size
#print axioms Cryptix.CertiFNDSA.Codec.compDecode_compEncode
#print axioms Cryptix.CertiFNDSA.Codec.sigEncode_size
#print axioms Cryptix.CertiFNDSA.Codec.sigDecode_s2_size
#print axioms Cryptix.CertiFNDSA.Core.barrettReduce32_eq_mod
#print axioms Cryptix.CertiFNDSA.Core.int32ToModQ_eq_emod
#print axioms Cryptix.CertiFNDSA.Core.berExpThreshold_neg_eq_zero
#print axioms Cryptix.CertiFNDSA.Core.verify_sound_norm_bound

/-- Executable Falcon-512 + fndsa16 smoke runner (for standalone `lake env lean --run`). -/
def runExecutableChecks : IO Unit := do
  let berOk :=
    berExpThreshold neg1e16 one == berExpThreshold zero one &&
    berExpThreshold neg1e16 halfC == berExpThreshold zero halfC &&
    berExpThreshold zero one == 0xfffffffffffffffd
  IO.println s!"[berExp 0-] regression (-1e-16 -> full 1.0*ccs): {berOk}"
  if !berOk then
    throw (IO.userError "berExp 0- regression failed")
  let ok16 := runFullSignVerifySuite basis16 0x31
  IO.println s!"[fndsa16] full sign/verify + 7 negative controls: {ok16}"
  if !ok16 then
    throw (IO.userError "fndsa16 suite failed")
  let ok512 := runFullSignVerifySuite basis512 0xA5
  IO.println s!"[falcon512] full sign/verify + 7 negative controls: {ok512}"
  if !ok512 then
    throw (IO.userError "falcon512 suite failed")
  match derivePublicKey basis512 with
  | none => throw (IO.userError "falcon512 derivePublicKey failed")
  | some pk =>
    let ek := expandKey basis512
    let msgs := #[ByteArray.empty, "Executable Falcon-512 verification check".toUTF8, mkSeqBytes 0x10 300]
    for idx in [0:msgs.size] do
      let msg := msgs[idx]!
      let nonce := mkSeqBytes (0x91 + idx * 17) 40
      let seed := mkSeqBytes (0x42 + idx * 29) 48
      match signWithExpandedKey ek msg nonce seed with
      | none => throw (IO.userError s!"falcon512 sign failed on msg #{idx}")
      | some sig =>
        let vOk := verify512 pk msg sig
        let vBad := verify512 pk (if msg.size > 0 then flipByte msg 0 else "x".toUTF8) sig
        IO.println s!"[falcon512 msg#{idx} len={msg.size}] pk={pk.size} B, sig={sig.size} B, verify={vOk}, tamperedMsg={vBad}"
        if !vOk || vBad then
          throw (IO.userError s!"falcon512 check failed on msg #{idx}")
  IO.println "ALL CertiFNDSA EXECUTABLE CHECKS PASSED"

end CryptixTest.CertiFndsaTests
