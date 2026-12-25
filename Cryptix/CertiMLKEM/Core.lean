/-
  NIST FIPS 203 (ML-KEM) core algorithms:
  - `K-PKE.KeyGen`, `K-PKE.Encrypt`, `K-PKE.Decrypt` (Algorithms 13, 14, 15)
  - `ML-KEM.KeyGen_internal` (Algorithm 16)
  - `ML-KEM.Encaps_internal` with full §7.2 encapsulation key modulus check (Algorithm 17)
  - `ML-KEM.Decaps_internal` with §7.3 hash check & branchless constant-time implicit
    rejection (`ctEqBytes` + `ctSelectBytes`, zero secret branches!) (Algorithm 18).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.Sha3
public import Cryptix.CertiMLKEM.Params
public import Cryptix.CertiMLKEM.Ntt
public import Cryptix.CertiMLKEM.Encoding

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLKEM.Core

open Cryptix.Sha3
open Cryptix.CertiMLKEM
open Cryptix.CertiMLKEM.Ntt
open Cryptix.CertiMLKEM.Encoding

/-! ## FIPS 203 Hash & PRF Wrappers (§4.1) -/

/-- `H(s) := SHA3-256(s)` (32 bytes). -/
@[inline] def hHash (s : ByteArray) : ByteArray := sha3_256 s

/-- `J(s) := SHAKE256(s, 32)` (32 bytes). -/
@[inline] def jHash (s : ByteArray) : ByteArray := shake256 s 32

/-- `G(c) := SHA3-512(c)` split into two 32-byte halves `(a, b)`. -/
@[inline] def gHash (c : ByteArray) : ByteArray × ByteArray :=
  let out := sha3_512 c
  (out.extract 0 32, out.extract 32 64)

/-- `PRF_η(s, b) := SHAKE256(s || byte(b), 64 * η)`. -/
@[inline] def prfEta (eta : Nat) (s : ByteArray) (b : UInt8) : ByteArray :=
  shake256 (s.push b) (64 * eta)

/-- Helper: concatenate `ρ || byte(j) || byte(i)` (34-byte `SampleNTT` seed). -/
@[inline] def xofSeed (rho : ByteArray) (j i : Nat) : ByteArray :=
  (rho.push j.toUInt8).push i.toUInt8

/-! ## Polynomial Vector & Matrix Helpers -/

def encodePolyVec12 (v : Array Poly) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (v.size * 384)
    for i in [0:v.size] do
      let p := if h : i < v.size then v[i]'h else Poly.zero
      out := out ++ byteEncode 12 p
    return out

def decodePolyVec12 (b : ByteArray) (k : Nat) : Array Poly :=
  Array.ofFn (n := k) fun i =>
    byteDecode 12 (b.extract (i.val * 384) ((i.val + 1) * 384))

def encodePolyVecD (d : Nat) (v : Array Poly) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (v.size * 32 * d)
    for i in [0:v.size] do
      let p := if h : i < v.size then v[i]'h else Poly.zero
      out := out ++ byteEncode d (compressPoly d p)
    return out

def decodeDecompressPolyVec (d : Nat) (b : ByteArray) (k : Nat) : Array Poly :=
  let chunk := 32 * d
  Array.ofFn (n := k) fun i =>
    decompressPoly d (byteDecode d (b.extract (i.val * chunk) ((i.val + 1) * chunk)))

def vecDotNTT (a b : Array Poly) : Poly :=
  Id.run do
    let mut acc := Poly.zero
    for j in [0:a.size] do
      let pa := if h : j < a.size then a[j]'h else Poly.zero
      let pb := if h : j < b.size then b[j]'h else Poly.zero
      acc := polyAdd acc (multiplyNTTs pa pb)
    return acc

/-! ## `K-PKE` Algorithms (FIPS 203 Algorithms 13, 14, 15) -/

/-- FIPS 203 Algorithm 13: `K-PKE.KeyGen(d)` returning `(ek_PKE, dk_PKE)`. -/
def kpkeKeyGen (p : Params) (d : ByteArray) : ByteArray × ByteArray :=
  let (rho, sigma) := gHash (d.push p.k.toUInt8)
  -- Generate `Â[i][j] = SampleNTT(ρ || j || i)` (note column-then-row order!).
  let sHat : Array Poly := Array.ofFn (n := p.k) fun i =>
    ntt (samplePolyCBD p.eta1 (prfEta p.eta1 sigma i.val.toUInt8))
  let eHat : Array Poly := Array.ofFn (n := p.k) fun i =>
    ntt (samplePolyCBD p.eta1 (prfEta p.eta1 sigma (p.k + i.val).toUInt8))
  let tHat : Array Poly := Array.ofFn (n := p.k) fun i =>
    let row := Array.ofFn (n := p.k) fun j => sampleNTT (xofSeed rho j.val i.val)
    let ei := if h : i.val < eHat.size then eHat[i.val]'h else Poly.zero
    polyAdd (vecDotNTT row sHat) ei
  let ekPke := encodePolyVec12 tHat ++ rho
  let dkPke := encodePolyVec12 sHat
  (ekPke, dkPke)

/-- FIPS 203 Algorithm 14: `K-PKE.Encrypt(ek_PKE, m, r)` returning `c = c1 || c2`. -/
def kpkeEncrypt (p : Params) (ekPke m r : ByteArray) : ByteArray :=
  let tHat := decodePolyVec12 (ekPke.extract 0 p.dkPkeSize) p.k
  let rho := ekPke.extract p.dkPkeSize p.ekSize
  let yHat : Array Poly := Array.ofFn (n := p.k) fun i =>
    ntt (samplePolyCBD p.eta1 (prfEta p.eta1 r i.val.toUInt8))
  let e1 : Array Poly := Array.ofFn (n := p.k) fun i =>
    samplePolyCBD p.eta2 (prfEta p.eta2 r (p.k + i.val).toUInt8)
  let e2 := samplePolyCBD p.eta2 (prfEta p.eta2 r (2 * p.k).toUInt8)
  -- `u[i] = INTT((Â^T ∘ ŷ)[i]) + e1[i]`, where `Â^T[i][j] = Â[j][i] = SampleNTT(ρ || i || j)`.
  let u : Array Poly := Array.ofFn (n := p.k) fun i =>
    let rowT := Array.ofFn (n := p.k) fun j => sampleNTT (xofSeed rho i.val j.val)
    let e1i := if h : i.val < e1.size then e1[i.val]'h else Poly.zero
    polyAdd (intt (vecDotNTT rowT yHat)) e1i
  let mu := decompressPoly 1 (byteDecode 1 m)
  let v := polyAdd (polyAdd (intt (vecDotNTT tHat yHat)) e2) mu
  encodePolyVecD p.du u ++ byteEncode p.dv (compressPoly p.dv v)

/-- FIPS 203 Algorithm 15: `K-PKE.Decrypt(dk_PKE, c)` returning 32-byte `m'`. -/
def kpkeDecrypt (p : Params) (dkPke c : ByteArray) : ByteArray :=
  let c1 := c.extract 0 p.c1Size
  let c2 := c.extract p.c1Size p.ctSize
  let uPrime := decodeDecompressPolyVec p.du c1 p.k
  let vPrime := decompressPoly p.dv (byteDecode p.dv c2)
  let sHat := decodePolyVec12 dkPke p.k
  let uPrimeHat := uPrime.map ntt
  let w := polySub vPrime (intt (vecDotNTT sHat uPrimeHat))
  byteEncode 1 (compressPoly 1 w)

/-! ## FIPS 203 §7.2 & §7.3 Input Validation Checks -/

/-- FIPS 203 §7.2 Encapsulation key check:
    1. Exact length `ek.size == 384 * k + 32`.
    2. Canonical modulus check: every decoded 12-bit coefficient is strictly `< 3329`
       (equivalently `ByteEncode_12(ByteDecode_12(ek[0..384k])) == ek[0..384k]`). -/
def checkEk (p : Params) (ek : ByteArray) : Bool :=
  if ek.size != p.ekSize then false
  else
    Id.run do
      let mut ok := true
      for i in [0:p.k] do
        let slice := ek.extract (i * 384) ((i + 1) * 384)
        let raw := byteDecodeRaw 12 slice
        for j in [0:256] do
          if raw.coeff j ≥ qU32 then
            ok := false
      return ok

/-- FIPS 203 §7.3 Decapsulation key check:
    1. Exact length `dk.size == 768 * k + 96`.
    2. Embedded encapsulation key passes `checkEk`.
    3. Hash check: `H(ek) == dk[768k + 32 .. 768k + 64]` (constant-time `ctEqBytes`). -/
def checkDk (p : Params) (dk : ByteArray) : Bool :=
  if dk.size != p.dkSize then false
  else
    let ekOff := p.dkPkeSize
    let hOff := ekOff + p.ekSize
    let ek := dk.extract ekOff hOff
    let hStored := dk.extract hOff (hOff + 32)
    checkEk p ek && (ctEqBytes (hHash ek) hStored == 1)

/-! ## `ML-KEM` Internal Algorithms (FIPS 203 Algorithms 16, 17, 18) -/

/-- FIPS 203 Algorithm 16: `ML-KEM.KeyGen_internal(d, z)` returning `(ek, dk)`. -/
def keygenInternal (p : Params) (d z : ByteArray) : Option (ByteArray × ByteArray) :=
  if d.size != 32 || z.size != 32 then none
  else
    let (ekPke, dkPke) := kpkeKeyGen p d
    let dk := dkPke ++ ekPke ++ hHash ekPke ++ z
    some (ekPke, dk)

/-- FIPS 203 Algorithm 17: `ML-KEM.Encaps_internal(ek, m)` returning `(K, c)`.
    Enforces full §7.2 encapsulation key modulus validation. -/
def encapsInternal (p : Params) (ek m : ByteArray) : Option (ByteArray × ByteArray) :=
  if m.size != 32 || !checkEk p ek then none
  else
    let (kShared, r) := gHash (m ++ hHash ek)
    let c := kpkeEncrypt p ek m r
    some (kShared, c)

/-- FIPS 203 Algorithm 18: `ML-KEM.Decaps_internal(dk, c)` returning 32-byte shared secret `K`.
    Performs unconditional re-encryption and branchless constant-time implicit rejection
    (`ctEqBytes` + `ctSelectBytes`) returning `J(z || c)` on any ciphertext mismatch. -/
def decapsInternal (p : Params) (dk c : ByteArray) : Option ByteArray :=
  if c.size != p.ctSize || !checkDk p dk then none
  else
    let ekOff := p.dkPkeSize
    let hOff := ekOff + p.ekSize
    let zOff := hOff + 32
    let dkPke := dk.extract 0 ekOff
    let ekPke := dk.extract ekOff hOff
    let h := dk.extract hOff zOff
    let z := dk.extract zOff (zOff + 32)
    let mPrime := kpkeDecrypt p dkPke c
    let (kPrime, rPrime) := gHash (mPrime ++ h)
    let kBar := jHash (z ++ c)
    let cPrime := kpkeEncrypt p ekPke mPrime rPrime
    -- Zero secret-dependent branch: always compute both `kPrime` and `kBar`,
    -- compare `c` vs `cPrime` in constant time, and select branchlessly.
    let eqFlag := ctEqBytes c cPrime
    some (ctSelectBytes eqFlag kPrime kBar)

end Cryptix.CertiMLKEM.Core
