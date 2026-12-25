/-
  NIST FIPS 204 (ML-DSA) bit-packing, key/signature encoding, hint encoding
  with strict canonical validation, and lattice sampling routines:
  - `SimpleBitPack` / `SimpleBitUnpack` (`t1` 10-bit, `w1` 4-bit)
  - `BitPack` / `BitUnpack` (`s1`/`s2`, `t0`, `z`)
  - `HintBitEncode` / `HintBitUnpack` (strict FIPS 204 Algorithm 21 checks)
  - `pkEncode`/`pkDecode`, `skEncode`/`skDecode`, `sigEncode`/`sigDecode`
  - `RejNTTPoly` / `ExpandA`, `RejBoundedPoly` / `ExpandS`, `ExpandMask`, `SampleInBall`.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.Sha3
public import Cryptix.CertiMLDSA.Params
public import Cryptix.CertiMLDSA.Ntt

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLDSA.Encoding

open Cryptix.Sha3
open Cryptix.CertiMLDSA
open Cryptix.CertiMLDSA.Ntt

/-! ## Generic LSB-First Bit Packing / Unpacking (Zero Secret Branches) -/

@[inline] def packBitAt (w : Nat) (f : Poly) (pos : Nat) : UInt8 :=
  let cIdx := pos / w
  let bOff := pos % w
  (((f.coeff cIdx) >>> bOff.toUInt32) &&& 1).toUInt8

/-- Pack 256 unsigned `bitWidth`-bit values LSB-first into exact `32 * bitWidth` bytes. -/
def simpleBitPack (bitWidth : Nat) (f : Poly) : ByteArray :=
  if bitWidth == 0 then ByteArray.empty
  else
    ByteArray.mk <| Array.ofFn (n := 32 * bitWidth) fun bIdx =>
      let base := bIdx.val * 8
      (packBitAt bitWidth f base)
        ||| (packBitAt bitWidth f (base + 1) <<< 1)
        ||| (packBitAt bitWidth f (base + 2) <<< 2)
        ||| (packBitAt bitWidth f (base + 3) <<< 3)
        ||| (packBitAt bitWidth f (base + 4) <<< 4)
        ||| (packBitAt bitWidth f (base + 5) <<< 5)
        ||| (packBitAt bitWidth f (base + 6) <<< 6)
        ||| (packBitAt bitWidth f (base + 7) <<< 7)

@[inline] def unpackBitAt (b : ByteArray) (pos : Nat) : UInt32 :=
  let byteIdx := pos >>> 3
  let bitOff := (pos &&& 7).toUInt8
  let byte := if h : byteIdx < b.size then b[byteIdx]'h else 0
  ((byte >>> bitOff) &&& 1).toUInt32

/-- Unpack 256 unsigned `bitWidth`-bit values LSB-first into a `Poly`. -/
def simpleBitUnpack (bitWidth : Nat) (b : ByteArray) : Poly :=
  Array.ofFn (n := 256) fun cIdx =>
    let base := cIdx.val * bitWidth
    Id.run do
      let mut v : UInt32 := 0
      for j in [0:bitWidth] do
        v := v ||| (unpackBitAt b (base + j) <<< j.toUInt32)
      return v

/-- FIPS 204 Algorithm 17: `BitPack(w, a, b)` packing `b - w[i] mod q` into `32 * bitWidth` bytes. -/
def bitPack (bVal : UInt32) (bitWidth : Nat) (w : Poly) : ByteArray :=
  let shifted := Array.ofFn (n := 256) fun i => subModQ bVal (w.coeff i.val)
  simpleBitPack bitWidth shifted

/-- FIPS 204 Algorithm 19: `BitUnpack(v, a, b)` mapping unpacked `u` to `b - u mod q`. -/
def bitUnpack (bVal : UInt32) (bitWidth : Nat) (bytes : ByteArray) : Poly :=
  let raw := simpleBitUnpack bitWidth bytes
  Array.ofFn (n := 256) fun i => subModQ bVal (raw.coeff i.val)

theorem simpleBitPack_size (bitWidth : Nat) (hw : 0 < bitWidth) (f : Poly) :
    (simpleBitPack bitWidth f).size = 32 * bitWidth := by
  unfold simpleBitPack
  have hne : (bitWidth == 0) = false := by simp [Nat.ne_of_gt hw]
  rw [hne]
  change (Array.ofFn (n := 32 * bitWidth) _).size = 32 * bitWidth
  simp

theorem bitPack_size (bVal : UInt32) (bitWidth : Nat) (hw : 0 < bitWidth) (w : Poly) :
    (bitPack bVal bitWidth w).size = 32 * bitWidth :=
  simpleBitPack_size bitWidth hw _

theorem simpleBitUnpack_size (bitWidth : Nat) (b : ByteArray) :
    (simpleBitUnpack bitWidth b).size = 256 := by
  simp [simpleBitUnpack]

/-! ## Key, `w1`, Hint, and Signature Codecs (FIPS 204 §7.2) -/

def packVecSimple (bitWidth : Nat) (v : Array Poly) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (v.size * 32 * bitWidth)
    for i in [0:v.size] do
      let p := if h : i < v.size then v[i]'h else Poly.zero
      out := out ++ simpleBitPack bitWidth p
    return out

def unpackVecSimple (bitWidth k : Nat) (b : ByteArray) : Array Poly :=
  let chunk := 32 * bitWidth
  Array.ofFn (n := k) fun i =>
    simpleBitUnpack bitWidth (b.extract (i.val * chunk) ((i.val + 1) * chunk))

def packVecSigned (bVal : UInt32) (bitWidth : Nat) (v : Array Poly) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity (v.size * 32 * bitWidth)
    for i in [0:v.size] do
      let p := if h : i < v.size then v[i]'h else Poly.zero
      out := out ++ bitPack bVal bitWidth p
    return out

def unpackVecSigned (bVal : UInt32) (bitWidth k : Nat) (b : ByteArray) : Array Poly :=
  let chunk := 32 * bitWidth
  Array.ofFn (n := k) fun i =>
    bitUnpack bVal bitWidth (b.extract (i.val * chunk) ((i.val + 1) * chunk))

/-- FIPS 204 Algorithm 22: `pkEncode(ρ, t1)`. -/
def pkEncode (rho : ByteArray) (t1 : Array Poly) : ByteArray :=
  rho ++ packVecSimple 10 t1

/-- FIPS 204 Algorithm 23: `pkDecode(pk)` returning `(ρ, t1)` or `none` on bad length. -/
def pkDecode (p : Params) (pk : ByteArray) : Option (ByteArray × Array Poly) :=
  if pk.size != p.pkSize then none
  else
    let rho := pk.extract 0 32
    let t1 := unpackVecSimple 10 p.k (pk.extract 32 p.pkSize)
    some (rho, t1)

/-- FIPS 204 Algorithm 24: `skEncode(ρ, K, tr, s1, s2, t0)`. -/
def skEncode (p : Params) (rho key tr : ByteArray) (s1 s2 t0 : Array Poly) : ByteArray :=
  rho ++ key ++ tr
    ++ packVecSigned p.eta.toUInt32 p.etaBits s1
    ++ packVecSigned p.eta.toUInt32 p.etaBits s2
    ++ packVecSigned halfTwoD.toUInt32 dBits t0

/-- Decoded ML-DSA secret key components. -/
structure SecretKey where
  rho : ByteArray
  key : ByteArray
  tr  : ByteArray
  s1  : Array Poly
  s2  : Array Poly
  t0  : Array Poly

/-- FIPS 204 Algorithm 25: `skDecode(sk)` returning `none` on invalid byte length. -/
def skDecode (p : Params) (sk : ByteArray) : Option SecretKey :=
  if sk.size != p.skSize then none
  else
    let rho := sk.extract 0 32
    let key := sk.extract 32 64
    let tr  := sk.extract 64 128
    let s1Len := p.l * p.polyEtaSize
    let s2Len := p.k * p.polyEtaSize
    let t0Len := p.k * Params.polyT0Size
    let offS1 := 128
    let offS2 := offS1 + s1Len
    let offT0 := offS2 + s2Len
    let s1 := unpackVecSigned p.eta.toUInt32 p.etaBits p.l (sk.extract offS1 offS2)
    let s2 := unpackVecSigned p.eta.toUInt32 p.etaBits p.k (sk.extract offS2 offT0)
    let t0 := unpackVecSigned halfTwoD.toUInt32 dBits p.k (sk.extract offT0 (offT0 + t0Len))
    some { rho, key, tr, s1, s2, t0 }

/-- FIPS 204 Algorithm 28: `w1Encode(w1)` (4 bits/coeff since `γ2 = (q-1)/32`). -/
def w1Encode (w1 : Array Poly) : ByteArray :=
  packVecSimple 4 w1

/-- FIPS 204 Algorithm 20: `HintBitEncode(h)` producing exact `ω + k` bytes. -/
def hintBitEncode (p : Params) (h : Array Poly) : ByteArray :=
  Id.run do
    let mut y := ByteArray.mk (Array.replicate (p.omega + p.k) 0)
    let mut index := 0
    for i in [0:p.k] do
      let hi := if hlt : i < h.size then h[i]'hlt else Poly.zero
      for j in [0:256] do
        if hi.coeff j != 0 && index < p.omega then
          y := y.set! index j.toUInt8
          index := index + 1
      y := y.set! (p.omega + i) index.toUInt8
    return y

/-- FIPS 204 Algorithm 21: `HintBitUnpack(y)` with strict canonical checks:
    monotonic end offsets `≤ ω`, strictly increasing position indices within each poly,
    and all unused tail bytes strictly zero. -/
def hintBitUnpack (p : Params) (y : ByteArray) : Option (Array Poly) :=
  if y.size != p.omega + p.k then none
  else
    Id.run do
      let mut h : Array Poly := Array.replicate p.k Poly.zero
      let mut index := 0
      for i in [0:p.k] do
        let limit := (if hlt : p.omega + i < y.size then y[p.omega + i]'hlt else 0).toNat
        if limit < index || limit > p.omega then
          return none
        let first := index
        let mut poly := Poly.zero
        while index < limit do
          let cur := (if hlt : index < y.size then y[index]'hlt else 0).toNat
          if index > first then
            let prev := (if hlt : index - 1 < y.size then y[index - 1]'hlt else 0).toNat
            if cur ≤ prev then
              return none
          poly := poly.set! cur 1
          index := index + 1
        h := h.set! i poly
      for i in [index:p.omega] do
        let b := if hlt : i < y.size then y[i]'hlt else 0
        if b != 0 then
          return none
      return some h

/-- FIPS 204 Algorithm 26: `sigEncode(c̃, z, h)`. -/
def sigEncode (p : Params) (cTilde : ByteArray) (z h : Array Poly) : ByteArray :=
  cTilde ++ packVecSigned p.gamma1.toUInt32 p.gamma1Bits z ++ hintBitEncode p h

/-- FIPS 204 Algorithm 27: `sigDecode(sig)` returning `(c̃, z, h)` or `none` on bad size/hint. -/
def sigDecode (p : Params) (sig : ByteArray) :
    Option (ByteArray × Array Poly × Array Poly) :=
  if sig.size != p.sigSize then none
  else
    let cLen := p.cTildeSize
    let zLen := p.l * p.polyZSize
    let cTilde := sig.extract 0 cLen
    let z := unpackVecSigned p.gamma1.toUInt32 p.gamma1Bits p.l (sig.extract cLen (cLen + zLen))
    let hBytes := sig.extract (cLen + zLen) p.sigSize
    match hintBitUnpack p hBytes with
    | none => none
    | some h => some (cTilde, z, h)

/-! ## Lattice Sampling Routines (FIPS 204 Algorithms 29–34) -/

/-- Consume triples from one `SHAKE128` block into `out` (FIPS 204 Algorithm 30). -/
def rejNttFromBlock (blk : ByteArray) (out : Poly) (count : Nat) :
    Nat → Nat → Poly × Nat
  | _, 0 => (out, count)
  | pos, fuel + 1 =>
    if count ≥ 256 then (out, count)
    else if h : pos + 2 < blk.size then
      let b0 := (blk[pos]'(by omega)).toUInt32
      let b1 := (blk[pos + 1]'(by omega)).toUInt32
      let b2 := (blk[pos + 2]'h).toUInt32 &&& 0x7F
      let cand := b0 + (b1 <<< 8) + (b2 <<< 16)
      if cand < qU32 then
        rejNttFromBlock blk (out.set! count cand) (count + 1) (pos + 3) fuel
      else
        rejNttFromBlock blk out count (pos + 3) fuel
    else (out, count)

def rejNttLoop (xof : XofState) (out : Poly) (count : Nat) : Nat → Poly
  | 0 => out
  | fuel + 1 =>
    if count ≥ 256 then out
    else
      let (blk, xof') := xof.squeezeBlock
      let (out', count') := rejNttFromBlock blk out count 0 (blk.size / 3)
      rejNttLoop xof' out' count' fuel

/-- FIPS 204 Algorithm 30: `RejNTTPoly(ρ)` (`ρ` is 34 bytes: `seed || byte(s) || byte(r)`). -/
def rejNTTPoly (seed : ByteArray) : Poly :=
  rejNttLoop (XofState.init128 seed) Poly.zero 0 64

/-- FIPS 204 Algorithm 32: `ExpandA(ρ)` producing `k × l` NTT-domain matrix `Â`.
    Note column-then-row byte order `ρ || byte(s) || byte(r)`. -/
def expandA (p : Params) (rho : ByteArray) : Array (Array Poly) :=
  Array.ofFn (n := p.k) fun r =>
    Array.ofFn (n := p.l) fun s =>
      rejNTTPoly ((rho.push s.val.toUInt8).push r.val.toUInt8)

/-- Branchless nibble decode for FIPS 204 `RejBoundedPoly` (zero `% 5` division,
    zero secret branches). Returns `(accept ∈ {0, 1}, coeff ∈ [0, q - 1])`.
    For `η = 2`, uses conditional subtractions `v - 5*(v ≥ 5) - 5*(v ≥ 10)` for `v < 15`.
    For `η = 4`, accepts iff `v < 9`. -/
@[inline] def ctDecodeBoundedNibble (eta : Nat) (v : UInt32) : UInt32 × UInt32 :=
  if eta == 2 then
    let accept := ctGtU32 15 v
    let ge5    := ctGeU32 v 5
    let ge10   := ctGeU32 v 10
    let mod5   := v - (5 * ge5) - (5 * ge10)
    (accept, subModQ 2 mod5)
  else
    let accept := ctGtU32 9 v
    (accept, subModQ 4 v)

/-- Constant-time order-preserving left-shift compaction network.
    Moves every element `i < m` with `valids[i] = 1` left by `rems[i] = i - dest[i]`
    to its exact destination `dest[i]` using ONLY fixed public array indices (`j`, `j - 2^k`)
    and branchless `ctSelectU32`. Zero secret branches, zero secret-indexed writes. -/
def ctCompactLeft (vals rems valids : Array UInt32) (m logSteps : Nat) : Array UInt32 :=
  Id.run do
    let mut v := vals
    let mut r := rems
    let mut ok := valids
    for k in [0:logSteps] do
      let s := 1 <<< k
      let ku := k.toUInt32
      for j in [s:m] do
        let vj := if h : j < v.size then v[j]'h else 0
        let rj := if h : j < r.size then r[j]'h else 0
        let okj := if h : j < ok.size then ok[j]'h else 0
        let move := okj &&& ((rj >>> ku) &&& 1)
        let dst := j - s
        let vd := if h : dst < v.size then v[dst]'h else 0
        let rd := if h : dst < r.size then r[dst]'h else 0
        let okd := if h : dst < ok.size then ok[dst]'h else 0
        v := v.set! dst (ctSelectU32 move vj vd)
        r := r.set! dst (ctSelectU32 move rj rd)
        ok := ok.set! dst (ctSelectU32 move 1 okd)
        ok := ok.set! j (ctSelectU32 move 0 okj)
    return v

/-- Fixed number of `SHAKE256` blocks squeezed per polynomial in `RejBoundedPoly`:
    5 blocks = 680 bytes = 1,360 nibbles (failure probability `< 2^{-580}` for `η = 4`
    and `< 2^{-2500}` for `η = 2`, strictly secret-independent XOF squeeze count). -/
def rejBoundedFixedBlocks : Nat := 5
def rejBoundedNibbles : Nat := rejBoundedFixedBlocks * 136 * 2
def rejBoundedCompactSteps : Nat := 11

/-- FIPS 204 Algorithm 31: constant-time `RejBoundedPoly(ρ)` (`ρ` is 66 bytes: `ρ' || le16(nonce)`).
    Always squeezes exact `rejBoundedFixedBlocks` (5) `SHAKE256` blocks (1,360 nibbles),
    decodes every nibble branchlessly via `ctDecodeBoundedNibble` (zero `% 5` division),
    and compacts the first 256 accepted coefficients into indices `[0, 256)` via
    `ctCompactLeft` in exact FIPS 204 byte-stream order without any secret-dependent
    branches, early XOF termination, or secret-indexed array writes. -/
def rejBoundedPoly (eta : Nat) (seed : ByteArray) : Poly :=
  Id.run do
    let m := rejBoundedNibbles
    let mut xof := XofState.init256 seed
    let mut vals : Array UInt32 := Array.replicate m 0
    let mut rems : Array UInt32 := Array.replicate m 0
    let mut valids : Array UInt32 := Array.replicate m 0
    let mut idx : Nat := 0
    let mut count : UInt32 := 0
    for _ in [0:rejBoundedFixedBlocks] do
      let (blk, xof') := xof.squeezeBlock
      xof := xof'
      for pos in [0:136] do
        let byte := if h : pos < blk.size then blk[pos]'h else 0
        let z0 := (byte &&& 0x0F).toUInt32
        let z1 := (byte >>> 4).toUInt32
        let (ok0Raw, c0) := ctDecodeBoundedNibble eta z0
        let ok0 := ok0Raw &&& ctGtU32 256 count
        vals := vals.set! idx c0
        rems := rems.set! idx (idx.toUInt32 - count)
        valids := valids.set! idx ok0
        count := count + ok0
        idx := idx + 1
        let (ok1Raw, c1) := ctDecodeBoundedNibble eta z1
        let ok1 := ok1Raw &&& ctGtU32 256 count
        vals := vals.set! idx c1
        rems := rems.set! idx (idx.toUInt32 - count)
        valids := valids.set! idx ok1
        count := count + ok1
        idx := idx + 1
    let compacted := ctCompactLeft vals rems valids m rejBoundedCompactSteps
    return compacted.extract 0 256

/-- Formal correctness of branchless `ctDecodeBoundedNibble` across all 16 nibble values
    for both FIPS 204 `η = 2` (ML-DSA-87) and `η = 4` (ML-DSA-65). -/
theorem ctDecodeBoundedNibble_spec :
    ∀ v : Fin 16,
      ctDecodeBoundedNibble 2 v.val.toUInt32 =
        (if v.val < 15 then 1 else 0,
         if v.val < 15 then subModQ 2 (v.val % 5).toUInt32 else subModQ 2 5) ∧
      ctDecodeBoundedNibble 4 v.val.toUInt32 =
        (if v.val < 9 then 1 else 0, subModQ 4 v.val.toUInt32) := by
  decide

/-- FIPS 204 Algorithm 33: `ExpandS(ρ')` returning `(s1, s2)`. -/
def expandS (p : Params) (rhoPrime : ByteArray) : Array Poly × Array Poly :=
  let s1 := Array.ofFn (n := p.l) fun r =>
    rejBoundedPoly p.eta ((rhoPrime.push r.val.toUInt8).push 0)
  let s2 := Array.ofFn (n := p.k) fun r =>
    rejBoundedPoly p.eta ((rhoPrime.push (r.val + p.l).toUInt8).push 0)
  (s1, s2)

/-- FIPS 204 Algorithm 34: `ExpandMask(ρ'', μ)` returning length-`l` masking vector `y`. -/
def expandMask (p : Params) (rhoPP : ByteArray) (mu : Nat) : Array Poly :=
  Array.ofFn (n := p.l) fun r =>
    let idx := mu + r.val
    let seed := (rhoPP.push idx.toUInt8).push (idx >>> 8).toUInt8
    let v := shake256 seed p.polyZSize
    bitUnpack p.gamma1.toUInt32 p.gamma1Bits v

/-- Helper: draw one byte from a buffered `XofState` stream. -/
def drawByte (xof : XofState) (buf : ByteArray) (pos : Nat) :
    UInt8 × XofState × ByteArray × Nat :=
  if h : pos < buf.size then (buf[pos]'h, xof, buf, pos + 1)
  else
    let (blk, xof') := xof.squeezeBlock
    let b := if h0 : 0 < blk.size then blk[0]'h0 else 0
    (b, xof', blk, 1)

def drawLeIndex (limit : Nat) (xof : XofState) (buf : ByteArray) (pos : Nat) :
    Nat → Nat × XofState × ByteArray × Nat
  | 0 => (0, xof, buf, pos)
  | fuel + 1 =>
    let (b, xof', buf', pos') := drawByte xof buf pos
    if b.toNat ≤ limit then (b.toNat, xof', buf', pos')
    else drawLeIndex limit xof' buf' pos' fuel

/-- FIPS 204 Algorithm 29: `SampleInBall(ρ)` producing polynomial `c ∈ R_q` with exact
    weight `τ` and coefficients in `{0, 1, q - 1}`. -/
def sampleInBall (p : Params) (rho : ByteArray) : Poly :=
  let (signsBytes, xof0) := (XofState.init256 rho).squeeze 8
  let signs : UInt64 :=
    Id.run do
      let mut s : UInt64 := 0
      for b in [0:8] do
        let byte := if h : b < signsBytes.size then signsBytes[b]'h else 0
        s := s ||| (byte.toUInt64 <<< (b * 8).toUInt64)
      return s
  Id.run do
    let mut c := Poly.zero
    let mut xof := xof0
    let mut buf := ByteArray.empty
    let mut pos := 0
    let start := 256 - p.tau
    for i in [start:256] do
      let (j, xof', buf', pos') := drawLeIndex i xof buf pos 1024
      xof := xof'; buf := buf'; pos := pos'
      let bitIdx := (i - start).toUInt64
      let signBit := (signs >>> bitIdx) &&& 1
      let val : UInt32 := if signBit == 0 then 1 else qU32 - 1
      let cj := c.coeff j
      c := c.set! i cj
      c := c.set! j val
    return c

end Cryptix.CertiMLDSA.Encoding
