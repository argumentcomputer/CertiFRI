import Cryptix.CertiFRI.P3.GoldilocksExt5

/-!
# Odd-Characteristic Multilinear & Coset-Folding Operations for `Cryptix.CertiWHIR`

Pure Mathlib-free executable primitives over `Goldilocks` (`p = 2^64 - 2^32 + 1`)
and its quintic extension `GoldilocksExt5 = Fp[X] / (X^5 - 3)`:

## Explicit lane-ordering and hypercube convention

* **LSB-first hypercube indexing:** index `i ∈ [0, 2^m)` encodes the Boolean
  hypercube vertex `(b_0, b_1, ..., b_{m-1})` with `b_j = (i >>> j) &&& 1`.
* **Odd-characteristic multilinear fold (NOT characteristic-2 `a + α(a + b)`!):**
  `foldPair α a b = (1 - α) * a + α * b`.
  Equivalently, `a + α * (b - a)`.
* **Equality polynomial (odd-characteristic):**
  `eq(x, y) = ∏_j ((1 - x_j) * (1 - y_j) + x_j * y_j)`.
* **Univariate-to-multilinear tensor evaluation point (LSB-first):**
  `univariateToMlPoint z m = #[z, z^2, z^4, ..., z^(2^(m-1))]`, so that
  `∑_{i=0}^{2^m - 1} c_i z^i = mleEval c (univariateToMlPoint z m)`.
* **Bit-reversed two-adic coset folding:**
  On a multiplicative coset `g · ⟨ω_d⟩` of size `2^d` (with `g = Goldilocks.generator = 7`),
  a leaf at index `idx ∈ [0, 2^(d - k))` stores the `2^k` evaluations of `f` on
  `{x_idx · ω_k^{bitrev(u, k)} : u ∈ [0, 2^k)}` where
  `x_idx = g · ω_d^{bitrev(idx, d - k)}`.
  Adjacent entries `(v0, v1)` correspond to `(y, -y)`, so one odd-char fold step is:
  - `f0 = (v0 + v1) * 2⁻¹`
  - `f1 = (v0 - v1) * 2⁻¹ * y⁻¹`
  - `out = (1 - α) * f0 + α * f1`
  which maps `f(X) = f0(X^2) + X · f1(X^2)` to `f_α(Y) = (1 - α) f0(Y) + α f1(Y)` at `Y = y^2`.
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3

/-- Multiplicative inverse of `2` in `Goldilocks` (`(p + 1) / 2`). -/
def invTwoBase : Goldilocks :=
  (Goldilocks.ofNat 2).inv

/-- Multiplicative inverse of `2` embedded in `GoldilocksExt5`. -/
def invTwoExt5 : GoldilocksExt5 :=
  GoldilocksExt5.embed invTwoBase

/-- Reverse the low `bits` bits of `n`. -/
def bitRev (n bits : Nat) : Nat :=
  let rec go (rem acc val : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 => go r ((acc <<< 1) ||| (val &&& 1)) (val >>> 1)
  go bits 0 n

/-- `x ^ n` in `Goldilocks` via binary exponentiation. -/
def powBase (x : Goldilocks) (n : Nat) : Goldilocks :=
  fieldPow x n

/-- `x ^ n` in `GoldilocksExt5` via binary exponentiation. -/
def powExt5 (x : GoldilocksExt5) (n : Nat) : GoldilocksExt5 :=
  fieldPow x n

/-- `x ^ (2 ^ k)` in `GoldilocksExt5` by repeated squaring. -/
def powTwoExt5 (x : GoldilocksExt5) (k : Nat) : GoldilocksExt5 :=
  fieldPowTwo x k

/-- `x ^ (2 ^ k)` in `Goldilocks` by repeated squaring. -/
def powTwoBase (x : Goldilocks) (k : Nat) : Goldilocks :=
  fieldPowTwo x k

/-- Powers `#[1, α, α^2, ..., α^(len - 1)]` in `GoldilocksExt5`. -/
def powersExt5 (α : GoldilocksExt5) (len : Nat) : Array GoldilocksExt5 :=
  Id.run do
    let mut out := Array.mkEmpty len
    let mut cur := GoldilocksExt5.one
    for _ in [0:len] do
      out := out.push cur
      cur := cur.mul α
    return out

/-- Odd-characteristic multilinear fold of a pair `(a, b)` at challenge `α`:
`(1 - α) * a + α * b` (NOT characteristic-2 `a + α * (a + b)`!). -/
@[inline] def foldPair (α a b : GoldilocksExt5) : GoldilocksExt5 :=
  let oneMinusAlpha := GoldilocksExt5.one.sub α
  (oneMinusAlpha.mul a).add (α.mul b)

/-- Single odd-characteristic LSB-first folding step halving a vector of length `2n`. -/
def foldEvalStep (evals : Array GoldilocksExt5) (α : GoldilocksExt5) :
    Option (Array GoldilocksExt5) :=
  if evals.size == 0 || evals.size % 2 != 0 then
    none
  else
    let half := evals.size / 2
    some <| Id.run do
      let mut out := Array.mkEmpty half
      for i in [0:half] do
        let a := evals[2 * i]!
        let b := evals[2 * i + 1]!
        out := out.push (foldPair α a b)
      return out

/-- Fold a `2^k`-element hypercube table (LSB-first) along challenges `alphas`
(`alphas[0]` folds adjacent pairs `(2*i, 2*i + 1)`). -/
def foldEvals (evals : Array GoldilocksExt5) (alphas : Array GoldilocksExt5) :
    Option GoldilocksExt5 := do
  if evals.size != 2 ^ alphas.size then
    none
  else
    let mut cur := evals
    for α in alphas do
      match foldEvalStep cur α with
      | some next => cur := next
      | none => failure
    if cur.size == 1 then some cur[0]! else none

/-- Multilinear extension evaluation `f̃(point)` over `GoldilocksExt5`, LSB-first. -/
def mleEval (evals : Array GoldilocksExt5) (point : Array GoldilocksExt5) :
    Option GoldilocksExt5 :=
  foldEvals evals point

/-- Odd-characteristic equality polynomial `eq(x, y) = ∏_j ((1 - x_j)(1 - y_j) + x_j y_j)`. -/
def eqEval (x y : Array GoldilocksExt5) : Option GoldilocksExt5 :=
  if x.size != y.size then
    none
  else
    some <| Id.run do
      let mut acc := GoldilocksExt5.one
      for i in [0:x.size] do
        let xi := x[i]!
        let yi := y[i]!
        let term := ((GoldilocksExt5.one.sub xi).mul (GoldilocksExt5.one.sub yi)).add (xi.mul yi)
        acc := acc.mul term
      return acc

/-- LSB-first table of `eq(b, point)` for all `b ∈ {0, 1}^point.size`:
at step `j` (for `r = point[j]`), entry `i` produces index `i` scaled by `(1 - r)`
and index `i + 2^j` scaled by `r`. -/
def eqEvalTableLsb (point : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  Id.run do
    let mut table := #[GoldilocksExt5.one]
    for r in point do
      let oneMinusR := GoldilocksExt5.one.sub r
      let len := table.size
      let mut next := Array.mkEmpty (len * 2)
      for i in [0:len] do
        next := next.push (table[i]!.mul oneMinusR)
      for i in [0:len] do
        next := next.push (table[i]!.mul r)
      table := next
    return table

/-- Univariate-to-multilinear tensor evaluation point (LSB-first):
`#[z, z^2, z^4, ..., z^(2^(m - 1))]`. -/
def univariateToMlPoint (z : GoldilocksExt5) (m : Nat) : Array GoldilocksExt5 :=
  Id.run do
    let mut out := Array.mkEmpty m
    let mut cur := z
    for _ in [0:m] do
      out := out.push cur
      cur := cur.mul cur
    return out

/-- Multilinear weight polynomial for a univariate evaluation claim `f(z) = ∑_i f_i z^i`
evaluated at `suffix` (LSB-first):
`univariateWeightEval z suffix = ∏_j ((1 - suffix[j]) + suffix[j] * z^(2^j))`.
On Boolean `b ∈ {0, 1}^m`, this equals `z^b` (unlike `eqEval`, which adds a
`(1 - z^(2^j))` factor on `b_j = 0`). -/
def univariateWeightEval (z : GoldilocksExt5) (suffix : Array GoldilocksExt5) :
    GoldilocksExt5 :=
  Id.run do
    let mut acc := GoldilocksExt5.one
    let mut zp := z
    for sj in suffix do
      let term := (GoldilocksExt5.one.sub sj).add (sj.mul zp)
      acc := acc.mul term
      zp := zp.mul zp
    return acc

/-- LSB-first table `#[1, z, z^2, ..., z^(2^m - 1)]` of `univariateWeightEval z b`
for all `b ∈ {0, 1}^m`. -/
def univariateWeightTableLsb (z : GoldilocksExt5) (m : Nat) : Array GoldilocksExt5 :=
  let len := 2 ^ m
  powersExt5 z len

/-- Evaluate a univariate polynomial in monomial basis `c_0 + c_1 X + ...` at `x`
using Horner's method (total structural recursion). -/
def evalUnivariateHorner (coeffs : Array GoldilocksExt5) (x : GoldilocksExt5) :
    GoldilocksExt5 :=
  let rec go : Nat → GoldilocksExt5 → GoldilocksExt5
    | 0, acc => acc
    | i + 1, acc => go i ((acc.mul x).add coeffs[i]!)
  go coeffs.size GoldilocksExt5.zero

/-- Dot product `∑_i a[i] * b[i]` in `GoldilocksExt5`. -/
def dotExt5 (a b : Array GoldilocksExt5) : Option GoldilocksExt5 :=
  if a.size != b.size then
    none
  else
    some <| Id.run do
      let mut acc := GoldilocksExt5.zero
      for i in [0:a.size] do
        acc := acc.add (a[i]!.mul b[i]!)
      return acc

/-- Starting coset evaluation point `x_leaf = g · ω_d^{bitrev(leafIdx, logLeaves)}`
for a `2^k`-element bit-reversed leaf in the multiplicative coset domain
`g · ⟨ω_d⟩` of size `2^logDomain` (`logLeaves = logDomain - k`). -/
def cosetLeafPoint (logDomain logLeaves leafIdx : Nat) : Option Goldilocks :=
  if logLeaves > logDomain || logDomain > TwoAdicOps.twoAdicity Goldilocks then
    none
  else if leafIdx >= 2 ^ logLeaves then
    none
  else
    let ω := Goldilocks.twoAdicGenerator logDomain
    let shift := Goldilocks.generator
    some (shift.mul (powBase ω (bitRev leafIdx logLeaves)))

/-- Exact coset points for all `2^k` entries of a bit-reversed leaf rooted at
`xLeaf`: entry `u` sits at `xLeaf · ω_k^{bitrev(u, k)}`. -/
def cosetLeafPoints (xLeaf : Goldilocks) (k : Nat) : Array Goldilocks :=
  let ωk := Goldilocks.twoAdicGenerator k
  Id.run do
    let mut pts := Array.mkEmpty (2 ^ k)
    for u in [0:2 ^ k] do
      pts := pts.push (xLeaf.mul (powBase ωk (bitRev u k)))
    return pts

/-- One odd-characteristic 2-to-1 coset-folding step over a bit-reversed leaf:
given `vals` of length `2 * m` and corresponding domain points `pts` of length `m`
(the even-slot points `p_i`, whose paired odd-slot points are `-p_i`), computes:
  `f0 = (v_{2i} + v_{2i+1}) / 2`
  `f1 = (v_{2i} - v_{2i+1}) / (2 * p_i)`
  `out[i] = (1 - α) * f0 + α * f1`
and squares the points `p_i ↦ p_i^2`. -/
def cosetFoldStep (vals : Array GoldilocksExt5) (pts : Array Goldilocks)
    (α : GoldilocksExt5) : Option (Array GoldilocksExt5 × Array Goldilocks) :=
  let half := vals.size / 2
  if vals.size == 0 || vals.size % 2 != 0 || pts.size != vals.size then
    none
  else
    let oneMinusAlpha := GoldilocksExt5.one.sub α
    Id.run do
      let mut outVals := Array.mkEmpty half
      let mut outPts := Array.mkEmpty half
      for i in [0:half] do
        let v0 := vals[2 * i]!
        let v1 := vals[2 * i + 1]!
        let p := pts[2 * i]!
        if p == Goldilocks.zero then
          return none
        let f0 := (v0.add v1).mul invTwoExt5
        let f1 := ((v0.sub v1).mul invTwoExt5).mul (GoldilocksExt5.embed p.inv)
        outVals := outVals.push ((oneMinusAlpha.mul f0).add (α.mul f1))
        outPts := outPts.push (p.mul p)
      return some (outVals, outPts)

/-- Fold a `2^k`-element bit-reversed coset leaf rooted at `xLeaf` with challenges
`alphas` (`alphas.size = k`), returning the folded evaluation `f_α(xLeaf^(2^k))`
and the folded point `xLeaf^(2^k)`. -/
def foldCosetLeaf (vals : Array GoldilocksExt5) (xLeaf : Goldilocks)
    (alphas : Array GoldilocksExt5) : Option (GoldilocksExt5 × Goldilocks) := do
  let k := alphas.size
  if vals.size != 2 ^ k then
    none
  else
    let mut curVals := vals
    let mut curPts := cosetLeafPoints xLeaf k
    for α in alphas do
      match cosetFoldStep curVals curPts α with
      | some (nv, np) =>
        curVals := nv
        curPts := np
      | none => failure
    if curVals.size == 1 && curPts.size == 1 then
      some (curVals[0]!, curPts[0]!)
    else
      none

/-- Odd-characteristic polynomial fold in monomial coefficient basis:
`f(X) = f_0(X^2) + X · f_1(X^2)` ↦ `(1 - α) f_0(Y) + α f_1(Y)`.
In coefficient order, pairs `(coeffs[2i], coeffs[2i+1])` map to
`(1 - α) * coeffs[2i] + α * coeffs[2i+1]`, which is identically `foldEvalStep`! -/
def foldCoeffsStep (coeffs : Array GoldilocksExt5) (α : GoldilocksExt5) :
    Option (Array GoldilocksExt5) :=
  foldEvalStep coeffs α

end Cryptix.CertiWHIR
