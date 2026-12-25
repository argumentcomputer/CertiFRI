/-
  NIST FIPS 204 (ML-DSA) core algorithms:
  - `ML-DSA.KeyGen_internal` (Algorithm 6)
  - `ML-DSA.Sign_internal` with bounded rejection-sampling loop (Algorithm 7)
  - `ML-DSA.Verify_internal` with strict norm/hint/size validation (Algorithm 8)
  - Pure-mode `ML-DSA.Sign` (deterministic & hedged, Algorithm 2) and
    `ML-DSA.Verify` (Algorithm 3) with domain prefix `[0, |ctx|] || ctx`.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.Sha3
public import Cryptix.CertiMLDSA.Params
public import Cryptix.CertiMLDSA.Ntt
public import Cryptix.CertiMLDSA.Encoding

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLDSA.Core

open Cryptix.Sha3
open Cryptix.CertiMLDSA
open Cryptix.CertiMLDSA.Ntt
open Cryptix.CertiMLDSA.Encoding

/-! ## Polynomial Vector & Matrix Arithmetic Helpers -/

def matVecMulNTT (aHat : Array (Array Poly)) (vHat : Array Poly) : Array Poly :=
  Array.ofFn (n := aHat.size) fun r =>
    Id.run do
      let row := if h : r.val < aHat.size then aHat[r.val]'h else #[]
      let mut acc := Poly.zero
      for s in [0:vHat.size] do
        let ars := if h : s < row.size then row[s]'h else Poly.zero
        let vs := if h : s < vHat.size then vHat[s]'h else Poly.zero
        acc := polyAdd acc (pointwiseMul ars vs)
      return acc

def polyVecAdd (a b : Array Poly) : Array Poly :=
  Array.ofFn (n := a.size) fun i =>
    let pa := if h : i.val < a.size then a[i.val]'h else Poly.zero
    let pb := if h : i.val < b.size then b[i.val]'h else Poly.zero
    polyAdd pa pb

def polyVecSub (a b : Array Poly) : Array Poly :=
  Array.ofFn (n := a.size) fun i =>
    let pa := if h : i.val < a.size then a[i.val]'h else Poly.zero
    let pb := if h : i.val < b.size then b[i.val]'h else Poly.zero
    polySub pa pb

def polyVecNeg (a : Array Poly) : Array Poly :=
  a.map polyNeg

def scalarVecMulNTT (cHat : Poly) (vHat : Array Poly) : Array Poly :=
  vHat.map (fun p => (pointwiseMul cHat p))

/-- Branchless infinity-norm check returning `UInt32` indicator (`1` iff every coefficient
    of every polynomial in `v` has `|coeff mod± q| < bound`, else `0`). Never exits early. -/
def checkNormVecLtU32 (v : Array Poly) (bound : UInt32) : UInt32 :=
  Id.run do
    let mut acc : UInt32 := 1
    for i in [0:v.size] do
      let p := if h : i < v.size then v[i]'h else Poly.zero
      for j in [0:256] do
        acc := acc &&& ctNormLtU32 (p.coeff j) bound
    return acc

/-- Branchless infinity-norm check: returns `true` iff every coefficient of every
    polynomial in `v` has `|coeff mod± q| < bound`. Never exits early. -/
@[inline] def checkNormVecLt (v : Array Poly) (bound : UInt32) : Bool :=
  checkNormVecLtU32 v bound == 1

/-- Compute Hamming weight of hint vector `h` in fixed-width `UInt32` (no branches). -/
def hintWeightU32 (h : Array Poly) : UInt32 :=
  Id.run do
    let mut w : UInt32 := 0
    for i in [0:h.size] do
      let hi := if hlt : i < h.size then h[i]'hlt else Poly.zero
      for j in [0:256] do
        w := w + (hi.coeff j &&& 1)
    return w

/-- Compute Hamming weight of hint vector `h`. -/
@[inline] def hintWeight (h : Array Poly) : Nat :=
  (hintWeightU32 h).toNat

/-- Encode FIPS 204 pure-mode representative prefix `M' = [0x00, |ctx|] || ctx || M`. -/
def encodePureMessage (msg ctx : ByteArray) : Option ByteArray :=
  if ctx.size > 255 then none
  else
    let prefixBytes := (ByteArray.emptyWithCapacity (2 + ctx.size + msg.size)).push 0 |>.push ctx.size.toUInt8
    some (prefixBytes ++ ctx ++ msg)

/-! ## `ML-DSA.KeyGen_internal` (FIPS 204 Algorithm 6) -/

/-- FIPS 204 Algorithm 6: `ML-DSA.KeyGen_internal(ξ)` from 32-byte seed `ξ`.
    Returns `(pk, sk)` with exact FIPS 204 byte lengths. -/
def keygenInternal (p : Params) (xi : ByteArray) : Option (ByteArray × ByteArray) :=
  if xi.size != 32 then none
  else
    let expanded := shake256 ((xi.push p.k.toUInt8).push p.l.toUInt8) 128
    let rho := expanded.extract 0 32
    let rhoPrime := expanded.extract 32 96
    let key := expanded.extract 96 128
    let aHat := expandA p rho
    let (s1, s2) := expandS p rhoPrime
    let s1Hat := s1.map ntt
    let t := polyVecAdd ((matVecMulNTT aHat s1Hat).map intt) s2
    let t1 := t.map (fun poly => Array.ofFn (n := 256) fun i => (power2Round (poly.coeff i.val)).1)
    let t0 := t.map (fun poly => Array.ofFn (n := 256) fun i => (power2Round (poly.coeff i.val)).2)
    let pk := pkEncode rho t1
    let tr := shake256 pk 64
    let sk := skEncode p rho key tr s1 s2 t0
    some (pk, sk)

/-! ## `ML-DSA.Sign_internal` (FIPS 204 Algorithm 7) -/

/-- Constant-time single-stage rejection-sampling loop for FIPS 204 Algorithm 7
    (`maxAttempts` bounded fuel). Unconditionally computes `(z, r0, ct0, h)` and all four
    acceptance predicates `(zOk, r0Ok, ct0Ok, hintOk)` in every iteration, combining them
    via bitwise `&&&` into a single final acceptance decision (zero two-stage timing leak). -/
def signLoop (p : Params)
    (aHat : Array (Array Poly)) (s1Hat s2Hat t0Hat : Array Poly)
    (mu rhoPP : ByteArray) (kappa : Nat) : Nat → Option ByteArray
  | 0 => none
  | fuel + 1 =>
    let y := expandMask p rhoPP kappa
    let yHat := y.map ntt
    let w := (matVecMulNTT aHat yHat).map intt
    let w1 := w.map (fun poly => Array.ofFn (n := 256) fun i => highBits (poly.coeff i.val))
    let cTilde := shake256 (mu ++ w1Encode w1) p.cTildeSize
    let c := sampleInBall p cTilde
    let cHat := ntt c
    let cs1 := (scalarVecMulNTT cHat s1Hat).map intt
    let cs2 := (scalarVecMulNTT cHat s2Hat).map intt
    let z := polyVecAdd y cs1
    let wMinusCs2 := polyVecSub w cs2
    let r0 := wMinusCs2.map (fun poly => Array.ofFn (n := 256) fun i => lowBits (poly.coeff i.val))
    let ct0 := (scalarVecMulNTT cHat t0Hat).map intt
    let negCt0 := polyVecNeg ct0
    let wMinusCs2PlusCt0 := polyVecAdd wMinusCs2 ct0
    let h : Array Poly := Array.ofFn (n := p.k) fun i =>
      let pNeg := if hlt : i.val < negCt0.size then negCt0[i.val]'hlt else Poly.zero
      let pBase := if hlt : i.val < wMinusCs2PlusCt0.size then wMinusCs2PlusCt0[i.val]'hlt else Poly.zero
      Array.ofFn (n := 256) fun j => makeHint (pNeg.coeff j.val) (pBase.coeff j.val)
    let zOkMask    : UInt32 := checkNormVecLtU32 z (p.gamma1 - p.beta).toUInt32
    let r0OkMask   : UInt32 := checkNormVecLtU32 r0 (p.gamma2 - p.beta).toUInt32
    let ct0OkMask  : UInt32 := checkNormVecLtU32 ct0 p.gamma2.toUInt32
    let hintOkMask : UInt32 := ctGeU32 p.omega.toUInt32 (hintWeightU32 h)
    let allOkMask  : UInt32 := zOkMask &&& r0OkMask &&& ct0OkMask &&& hintOkMask
    if allOkMask == 1 then
      some (sigEncode p cTilde z h)
    else
      signLoop p aHat s1Hat s2Hat t0Hat mu rhoPP (kappa + p.l) fuel

/-- FIPS 204 Algorithm 7: `ML-DSA.Sign_internal(sk, M', rnd)`.
    `rnd` must be exact 32 bytes (`0^32` for deterministic signing). -/
def signInternal (p : Params) (sk msgPrime rnd : ByteArray) (maxAttempts : Nat := 1024) :
    Option ByteArray :=
  if rnd.size != 32 then none
  else
    match skDecode p sk with
    | none => none
    | some s =>
      let s1Hat := s.s1.map ntt
      let s2Hat := s.s2.map ntt
      let t0Hat := s.t0.map ntt
      let aHat := expandA p s.rho
      let mu := shake256 (s.tr ++ msgPrime) 64
      let rhoPP := shake256 (s.key ++ rnd ++ mu) 64
      signLoop p aHat s1Hat s2Hat t0Hat mu rhoPP 0 maxAttempts

/-- FIPS 204 Algorithm 2: pure-mode `ML-DSA.Sign(sk, M, ctx, rnd)` (`ctx.size ≤ 255`). -/
def sign (p : Params) (sk msg ctx rnd : ByteArray) (maxAttempts : Nat := 1024) :
    Option ByteArray :=
  match encodePureMessage msg ctx with
  | none => none
  | some msgPrime => signInternal p sk msgPrime rnd maxAttempts

/-- Pure-mode deterministic signing (`rnd = 0^32`). -/
def signDeterministic (p : Params) (sk msg ctx : ByteArray) (maxAttempts : Nat := 1024) :
    Option ByteArray :=
  sign p sk msg ctx (ByteArray.mk (Array.replicate 32 0)) maxAttempts

/-! ## `ML-DSA.Verify_internal` (FIPS 204 Algorithm 8) -/

/-- FIPS 204 Algorithm 8: `ML-DSA.Verify_internal(pk, M', sig)`.
    Enforces exact `pk`/`sig` sizes, strict canonical hint decoding (`hintBitUnpack`),
    strict `‖z‖_∞ < γ1 - β`, and constant-time comparison of `c̃` vs `c̃'`. -/
def verifyInternal (p : Params) (pk msgPrime sig : ByteArray) : Bool :=
  match pkDecode p pk, sigDecode p sig with
  | some (rho, t1), some (cTilde, z, h) =>
    if !checkNormVecLt z (p.gamma1 - p.beta).toUInt32 then false
    else if hintWeight h > p.omega then false
    else
      let aHat := expandA p rho
      let tr := shake256 pk 64
      let mu := shake256 (tr ++ msgPrime) 64
      let c := sampleInBall p cTilde
      let cHat := ntt c
      let zHat := z.map ntt
      let azHat := matVecMulNTT aHat zHat
      let t1ShiftedHat := t1.map (fun poly => ntt (polyShiftD poly))
      let ct1Hat := scalarVecMulNTT cHat t1ShiftedHat
      let wApprox := (polyVecSub azHat ct1Hat).map intt
      let w1Prime : Array Poly := Array.ofFn (n := p.k) fun i =>
        let hi := if hlt : i.val < h.size then h[i.val]'hlt else Poly.zero
        let wi := if hlt : i.val < wApprox.size then wApprox[i.val]'hlt else Poly.zero
        Array.ofFn (n := 256) fun j => useHint (hi.coeff j.val) (wi.coeff j.val)
      let cTildePrime := shake256 (mu ++ w1Encode w1Prime) p.cTildeSize
      ctEqBytes cTilde cTildePrime
  | _, _ => false

/-- FIPS 204 Algorithm 3: pure-mode `ML-DSA.Verify(pk, M, ctx, sig)` (`ctx.size ≤ 255`). -/
def verify (p : Params) (pk msg ctx sig : ByteArray) : Bool :=
  match encodePureMessage msg ctx with
  | none => false
  | some msgPrime => verifyInternal p pk msgPrime sig

end Cryptix.CertiMLDSA.Core
