import Cryptix.CertiWHIR.Sumcheck
import Cryptix.CertiWHIR.Wire
import Cryptix.CertiWHIR.Prover.Multilinear

/-!
# Odd-Characteristic Quadratic Sumcheck Prover, PoW Grinder & Two-Cursor Wire Encoder

Pure-Lean (`Init`-only, zero `partial`, zero `while`) prover components matching
`Cryptix.CertiWHIR.{Sumcheck,Wire,Verify,VerifyZk}` and Rust `whir-prover/src/{sumcheck,wire,transcript}.rs`
bit-for-bit:

* **`ProofWriter`:** Two-cursor proof assembler (`header4 || front || reverse(openings)`)
  so the verifier's forward `front` cursor and backward `back` cursor meet cleanly at
  `front == back`.
* **Odd-characteristic degree-2 `Fp^5` sumcheck prover (`proveSumcheckRounds`):**
  computes `(c0, c1, c2)` with `c0 = ∑ f[2i] w[2i]`, `c2 = ∑ (f[2i+1] - f[2i])(w[2i+1] - w[2i])`,
  and `c1 = claim - 2 * c0 - c2`, emits `(c0, c2)` to `ProofWriter`, absorbs under
  `Blake2bDomain.whirSumcheck`, squeezes `α : GoldilocksExt5`, advances `claim := h(α)`,
  and folds both `f` and `w` LSB-first.
* **Fast single-block PoW grinder (`grindPow`):** finds the smallest canonical
  `Goldilocks` nonce `n ≥ 0` whose `BLAKE2b-512(.whirPow, nonce_le || state).w0`
  has low `qpow` bits equal to zero, matching Rust `WhirChallenger::grind_pow` bit-for-bit.
* **Generic small-node Lagrange interpolation & `ZookMaskPoly`** for separable degree-`d`
  sumcheck masking.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Prover

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-! ## Two-cursor `ProofWriter` -/

/-- Two-cursor WHIR proof writer matching `Cryptix.CertiWHIR.TwoCursor` and Rust
`whir_prover::wire::ProofWriter` byte-for-byte.

Absorbed transcript bytes append to `front`; unabsorbed pruned Merkle openings are
recorded in protocol order in `openings` (each already in reverse verifier read order)
and emitted in reverse round order by `intoProof`. -/
structure ProofWriter where
  header : ByteArray
  front : ByteArray
  openings : Array ByteArray
  deriving Inhabited

namespace ProofWriter

/-- Initialize a `ProofWriter` with a 4-byte `Ix 0.6.0` header prefix. -/
def init (header : ByteArray) : ProofWriter :=
  { header := header, front := ByteArray.empty, openings := #[] }

/-- Number of bytes currently written to the front cursor section. -/
def frontSize (w : ProofWriter) : Nat := w.front.size

/-- Total byte length of all recorded Merkle openings. -/
def openingsBytes (w : ProofWriter) : Nat :=
  let rec go (rem idx acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 => go r (idx + 1) (acc + w.openings[idx]!.size)
  go w.openings.size 0 0

/-- Append raw bytes to the front cursor section. -/
@[inline] def pushFrontBytes (w : ProofWriter) (bs : ByteArray) : ProofWriter :=
  { w with front := w.front ++ bs }

/-- Append a 64-byte `Digest64` (8 LE `UInt64` words) to the front cursor. -/
@[inline] def pushDigest64 (w : ProofWriter) (d : Digest64) : ProofWriter :=
  { w with front := Cryptix.CertiFRI.P3.V7.pushDigest64 w.front d }

/-- Append a canonical 8-byte `Goldilocks` element to the front cursor. -/
@[inline] def pushBase (w : ProofWriter) (x : Goldilocks) : ProofWriter :=
  { w with front := x.pushBytes w.front }

/-- Append a canonical 40-byte `GoldilocksExt5` element to the front cursor. -/
@[inline] def pushExt5 (w : ProofWriter) (x : GoldilocksExt5) : ProofWriter :=
  { w with front := GoldilocksExt5.pushBytes w.front x }

/-- Append an array of canonical `GoldilocksExt5` elements to the front cursor. -/
def pushExt5Array (w : ProofWriter) (xs : Array GoldilocksExt5) : ProofWriter :=
  let rec go (rem idx : Nat) (buf : ByteArray) : ByteArray :=
    match rem with
    | 0 => buf
    | r + 1 => go r (idx + 1) (GoldilocksExt5.pushBytes buf xs[idx]!)
  { w with front := go xs.size 0 w.front }

/-- Record one round's pruned Merkle opening (already in reverse back-cursor read order). -/
@[inline] def pushOpening (w : ProofWriter) (opening : ByteArray) : ProofWriter :=
  { w with openings := w.openings.push opening }

/-- Finalize the wire proof: `header || front || openings[R-1] || ... || openings[0]`. -/
def intoProof (w : ProofWriter) : ByteArray :=
  let total := w.header.size + w.front.size + w.openingsBytes
  let out0 := ByteArray.emptyWithCapacity total ++ w.header ++ w.front
  let rec go (rem : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | idx + 1 => go idx (acc ++ w.openings[idx]!)
  go w.openings.size out0

end ProofWriter

/-! ## Odd-characteristic quadratic (`degree-2`) `Fp^5` sumcheck prover -/

/-- Compute `(c0, c1, c2)` for one odd-characteristic degree-2 sumcheck round on
`h(X) = ∑_i f_i(X) * w_i(X)`, checking `h(0) + h(1) == claim` and returning
`c1 = claim - 2 * c0 - c2` (matching `sumcheckRecoverC1` bit-for-bit!). -/
def degree2RoundCoeffs (f w : Array GoldilocksExt5) (claim : GoldilocksExt5) :
    Option (GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) :=
  if f.size != w.size || f.size == 0 || f.size % 2 != 0 then
    none
  else
    let pairs := f.size / 2
    let rec go (rem i : Nat) (c0 h1 c2 : GoldilocksExt5) :
        GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 :=
      match rem with
      | 0 => (c0, h1, c2)
      | r + 1 =>
        let f0 := f[2 * i]!
        let f1 := f[2 * i + 1]!
        let w0 := w[2 * i]!
        let w1 := w[2 * i + 1]!
        let df := f1.sub f0
        let dw := w1.sub w0
        go r (i + 1) (c0.add (f0.mul w0)) (h1.add (f1.mul w1)) (c2.add (df.mul dw))
    let (c0, h1, c2) := go pairs 0 GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero
    if c0.add h1 != claim then
      none
    else
      let c1 := sumcheckRecoverC1 claim c0 c2
      some (c0, c1, c2)

/-- Result of running `rounds` quadratic sumcheck prover steps. -/
structure SumcheckProverState where
  f : Array GoldilocksExt5
  w : Array GoldilocksExt5
  claim : GoldilocksExt5
  writer : ProofWriter
  ch : V7Challenger
  alphas : Array GoldilocksExt5

/-- Execute `rounds` odd-characteristic degree-2 sumcheck prover rounds over `(f, w, claim)`:
emits `(c0, c2)` to `writer`, observes `(c0, c2)` under `Blake2bDomain.whirSumcheck`,
squeezes `α`, advances `claim := c0 + α * (c1 + α * c2)`, and folds `f` and `w` LSB-first. -/
def proveSumcheckRounds (f w : Array GoldilocksExt5) (claim : GoldilocksExt5)
    (rounds : Nat) (writer : ProofWriter) (ch : V7Challenger) :
    Option SumcheckProverState :=
  let rec go (rem : Nat) (fCur wCur : Array GoldilocksExt5) (claimCur : GoldilocksExt5)
      (wr : ProofWriter) (t : V7Challenger) (alphas : Array GoldilocksExt5) :
      Option SumcheckProverState :=
    match rem with
    | 0 =>
      some {
        f := fCur
        w := wCur
        claim := claimCur
        writer := wr
        ch := t
        alphas := alphas
      }
    | r + 1 => do
      let (c0, c1, c2) ← degree2RoundCoeffs fCur wCur claimCur
      let wr1 := (wr.pushExt5 c0).pushExt5 c2
      let t1 := observeTagged t .whirSumcheck (encodeSumcheckRound c0 c2)
      let (t2, α) ← sampleChallengeExt5 t1
      let nextClaim := sumcheckEvalDeg2 c0 c1 c2 α
      let fNext ← foldLsbOnce fCur α
      let wNext ← foldLsbOnce wCur α
      go r fNext wNext nextClaim wr1 t2 (alphas.push α)
  go rounds f w claim writer ch (Array.emptyWithCapacity rounds)

/-! ## Fast single-block `BLAKE2b-512` PoW grinding -/

/-- Default deterministic trial fuel for `qpow`-bit PoW grinding (`≥ 64 * 2^qpow`,
clamped to `[65536, Goldilocks.order]`). -/
def defaultPowFuel (qpow : Nat) : Nat :=
  if qpow == 0 then 1
  else if qpow >= 58 then Goldilocks.order
  else
    let want := 1 <<< (qpow + 6)
    let lo := if want < 65536 then 65536 else want
    if lo > Goldilocks.order then Goldilocks.order else lo

/-- Fast single-block `BLAKE2b-512` PoW digest for a pre-flushed challenger state
`st` and raw `nonce : UInt64`: compresses the exact 72-byte block
`nonce_le || st.w0..st.w7` with `tLo = 72, tHi = 0, isLast = true`, matching
`Cryptix.CertiWHIR.powDigest` bit-for-bit with zero `ByteArray` allocations. -/
@[inline] def powDigestFast (powInit st : Digest64) (nonce : UInt64) : Digest64 :=
  Blake2b.compress powInit
    ⟨nonce, st.w0, st.w1, st.w2, st.w3, st.w4, st.w5, st.w6, st.w7, 0, 0, 0, 0, 0, 0, 0⟩
    72 0 true

/-- Find the smallest canonical `Goldilocks` nonce `n ≥ 0` such that
`(whirPow(nonce_le || chFlushed.state).w0 &&& ((1 <<< qpow) - 1)) == 0`,
then observe the winning `powHash` into the transcript.
Matches Rust `WhirChallenger::grind_pow` (smallest canonical witness) bit-for-bit! -/
def grindPow (ch : V7Challenger) (qpow : Nat) (maxTrials : Nat := defaultPowFuel qpow) :
    Option (Goldilocks × V7Challenger) :=
  if qpow == 0 then
    some (Goldilocks.zero, ch.flushIfPending)
  else if qpow >= 64 then
    none
  else
    let chFlushed := ch.flushIfPending
    let powInit := Blake2bDomain.whirPow.initState
    let st := chFlushed.state
    let mask : UInt64 := (1 <<< qpow.toUInt64) - 1
    let rec go (rem : Nat) (nonce : UInt64) : Option (Goldilocks × V7Challenger) :=
      match rem with
      | 0 => none
      | r + 1 =>
        match Goldilocks.ofCanonical? nonce with
        | none => none
        | some g =>
          let d := powDigestFast powInit st nonce
          if (d.w0 &&& mask) == 0 then
            some (g, chFlushed.observeDigest64 d)
          else
            go r (nonce + 1)
    go maxTrials 0

/-! ## Generic small-degree interpolation & `ZookMaskPoly` helpers -/

/-- Lagrange interpolation of `[c_0, ..., c_d]` from evaluations at `0, 1, ..., d`
over `GoldilocksExt5` (for small `d ≤ 8`). -/
def interpolateSmallNodes (evals : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  let n := evals.size
  let rec shiftSub (xj : GoldilocksExt5) : Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, basis => basis.setIfInBounds 0 ((xj.neg).mul basis[0]!)
    | k + 1, basis =>
      let prev := basis[k]!
      let cur := basis[k + 1]!
      let basis' := basis.setIfInBounds (k + 1) (prev.sub (xj.mul cur))
      shiftSub xj k basis'
  let rec innerLoop (i : Nat) (xi : GoldilocksExt5) (rem j : Nat)
      (denom : GoldilocksExt5) (basis : Array GoldilocksExt5) :
      GoldilocksExt5 × Array GoldilocksExt5 :=
    match rem with
    | 0 => (denom, basis)
    | r + 1 =>
      if j == i then
        innerLoop i xi r (j + 1) denom basis
      else
        let xj := GoldilocksExt5.embed (Goldilocks.ofNat j)
        let denom' := denom.mul (xi.sub xj)
        let basis' := if n == 0 then basis else shiftSub xj (n - 1) basis
        innerLoop i xi r (j + 1) denom' basis'
  let rec addScaled (scale : GoldilocksExt5) (basis : Array GoldilocksExt5)
      (rem k : Nat) (coeffs : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => coeffs
    | r + 1 =>
      let ck := coeffs[k]!
      addScaled scale basis r (k + 1) (coeffs.setIfInBounds k (ck.add (scale.mul basis[k]!)))
  let rec outerLoop (rem i : Nat) (coeffs : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => coeffs
    | r + 1 =>
      let basis0 := (Array.replicate n GoldilocksExt5.zero).setIfInBounds 0 GoldilocksExt5.one
      let xi := GoldilocksExt5.embed (Goldilocks.ofNat i)
      let (denom, basis) := innerLoop i xi n 0 GoldilocksExt5.one basis0
      let scale := evals[i]!.mul denom.inv
      let coeffs' := addScaled scale basis n 0 coeffs
      outerLoop r (i + 1) coeffs'
  outerLoop n 0 (Array.replicate n GoldilocksExt5.zero)

/-- ZOOK (`ePrint 2026/391`) separable degree-`d` masking polynomial:
`g(X_0, ..., X_{m-1}) = g_0 + ∑_{j=0}^{m-1} ∑_{e=1}^{d} g_{j,e} X_j^e`. -/
structure ZookMaskPoly where
  numVars : Nat
  degree : Nat
  g0 : GoldilocksExt5
  /-- `coeffs[j][e - 1] = g_{j,e}` for `0 ≤ j < numVars`, `1 ≤ e ≤ degree`. -/
  coeffs : Array (Array GoldilocksExt5)
  deriving DecidableEq, Repr, Inhabited

namespace ZookMaskPoly

/-- Construct a `ZookMaskPoly` from a flat array of length `1 + numVars * degree`. -/
def fromFlatArray (numVars degree : Nat) (xs : Array GoldilocksExt5) : Option ZookMaskPoly :=
  if xs.size != 1 + numVars * degree then
    none
  else
    let rec buildRows (rem j : Nat) (acc : Array (Array GoldilocksExt5)) :
        Array (Array GoldilocksExt5) :=
      match rem with
      | 0 => acc
      | r + 1 =>
        let base := 1 + j * degree
        buildRows r (j + 1) (acc.push (xs.extract base (base + degree)))
    some {
      numVars := numVars
      degree := degree
      g0 := xs[0]!
      coeffs := buildRows numVars 0 (Array.emptyWithCapacity numVars)
    }

/-- Exact Boolean hypercube sum `∑_{x ∈ {0,1}^m} g(x)`. -/
def hypercubeSum (g : ZookMaskPoly) : GoldilocksExt5 :=
  if g.numVars == 0 then
    g.g0
  else
    let twoM := Goldilocks.ofNat (2 ^ g.numVars)
    let twoM1 := Goldilocks.ofNat (2 ^ (g.numVars - 1))
    let rec sumRow (row : Array GoldilocksExt5) (rem k : Nat) (acc : GoldilocksExt5) :
        GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | r + 1 => sumRow row r (k + 1) (acc.add row[k]!)
    let rec sumAll (rem j : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | r + 1 =>
        let row := g.coeffs[j]!
        sumAll r (j + 1) (sumRow row row.size 0 acc)
    let sumCoeffs := sumAll g.coeffs.size 0 GoldilocksExt5.zero
    (scaleBaseExt5 twoM g.g0).add (scaleBaseExt5 twoM1 sumCoeffs)

/-- Evaluate `g(point)` directly (`point.size == g.numVars`). -/
def eval (g : ZookMaskPoly) (point : Array GoldilocksExt5) : Option GoldilocksExt5 :=
  if point.size != g.numVars then
    none
  else
    let rec evalRow (row : Array GoldilocksExt5) (x : GoldilocksExt5) (rem k : Nat)
        (xPow acc : GoldilocksExt5) : GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | r + 1 => evalRow row x r (k + 1) (xPow.mul x) (acc.add (row[k]!.mul xPow))
    let rec go (rem j : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | r + 1 =>
        let row := g.coeffs[j]!
        let x := point[j]!
        go r (j + 1) (evalRow row x row.size 0 x acc)
    some (go g.numVars 0 g.g0)

end ZookMaskPoly

end Cryptix.CertiWHIR.Prover
