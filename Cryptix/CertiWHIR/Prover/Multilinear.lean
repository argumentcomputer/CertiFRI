import Cryptix.CertiWHIR.Multilinear

/-!
# Pure-Lean Multilinear Algebra & Radix-2 Coset RS Encoding for `Cryptix.CertiWHIR.Prover`

Zero-Mathlib, zero-`partial`, `Init`-only prover primitives over `Goldilocks`
(`p = 2^64 - 2^32 + 1`) and `GoldilocksExt5` (`Fp[X] / (X^5 - 3)`), structured
with explicit first-order structural recursion on `Nat` (no `while`, no `partial`,
no hidden closures in hot loops) for clean `IxCC` compilation:

* **LSB-first odd-characteristic multilinear operations:**
  `foldPairExt5`, `foldLsbOnce`, `mleEvalExt5`, `mleEvalBase`, `eqEvalTable`,
  `powEval`, `addPowWeightTable`, `hornerEvalBase`, `hornerEvalExt5`,
  `dotBaseExt5`, `dotExt5Prod`.
* **Radix-2 Gentleman-Sande (DIF) coset NTT over `g · ⟨ω_d⟩` (`g = 7`):**
  produces evaluations directly in **bit-reversed row order**, matching
  Plonky3's `Radix2DitParallel::coset_dft_batch(_, Val::GENERATOR).bit_reverse_rows()`
  and `Cryptix.CertiWHIR.cosetLeafPoint` / `cosetLeafPoints` bit-for-bit without
  an extra bit-reversal permutation pass.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Prover

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR

/-! ## Scalar / extension helpers -/

/-- Multiply a `GoldilocksExt5` element by a base-field `Goldilocks` scalar (5 base muls). -/
@[inline] def scaleBaseExt5 (s : Goldilocks) (x : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨x.c0.mul s, x.c1.mul s, x.c2.mul s, x.c3.mul s, x.c4.mul s⟩

/-- Odd-characteristic multilinear fold `(1 - α) * a + α * b = a + α * (b - a)` (1 ext5 mul). -/
@[inline] def foldPairExt5 (α a b : GoldilocksExt5) : GoldilocksExt5 :=
  a.add (α.mul (b.sub a))

/-- `#[1, x, x^2, ..., x^(len - 1)]` in `Goldilocks`. -/
def powersBase (x : Goldilocks) (len : Nat) : Array Goldilocks :=
  let rec go (rem : Nat) (cur : Goldilocks) (acc : Array Goldilocks) : Array Goldilocks :=
    match rem with
    | 0 => acc
    | r + 1 => go r (cur.mul x) (acc.push cur)
  go len Goldilocks.one (Array.emptyWithCapacity len)

/-- `#[1, α, α^2, ..., α^(len - 1)]` in `GoldilocksExt5`. -/
def powersExt5Prover (α : GoldilocksExt5) (len : Nat) : Array GoldilocksExt5 :=
  let rec go (rem : Nat) (cur : GoldilocksExt5) (acc : Array GoldilocksExt5) :
      Array GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 => go r (cur.mul α) (acc.push cur)
  go len GoldilocksExt5.one (Array.emptyWithCapacity len)

/-! ## LSB-first multilinear folding, MLE evaluation, and weight tables -/

/-- Fold an even-length `GoldilocksExt5` table along its LSB variable with challenge `α`. -/
def foldLsbOnce (evals : Array GoldilocksExt5) (α : GoldilocksExt5) :
    Option (Array GoldilocksExt5) :=
  if evals.size == 0 || evals.size % 2 != 0 then
    none
  else
    let half := evals.size / 2
    let rec go (rem i : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | r + 1 =>
        let a := evals[2 * i]!
        let b := evals[2 * i + 1]!
        go r (i + 1) (acc.push (foldPairExt5 α a b))
    some (go half 0 (Array.emptyWithCapacity half))

/-- Fold a `2^m` `GoldilocksExt5` table along challenges `point[0..m-1]` (LSB-first). -/
def mleEvalExt5 (evals point : Array GoldilocksExt5) : Option GoldilocksExt5 :=
  if evals.size != 2 ^ point.size then
    none
  else
    let rec go (rem idx : Nat) (cur : Array GoldilocksExt5) : Option GoldilocksExt5 :=
      match rem with
      | 0 => if cur.size == 1 then some cur[0]! else none
      | r + 1 =>
        match foldLsbOnce cur point[idx]! with
        | some next => go r (idx + 1) next
        | none => none
    go point.size 0 evals

/-- Fold a `2^m` base-field `Goldilocks` table along `point[0..m-1]` (LSB-first). -/
def mleEvalBase (evals : Array Goldilocks) (point : Array GoldilocksExt5) :
    Option GoldilocksExt5 :=
  if evals.size != 2 ^ point.size then
    none
  else if point.size == 0 then
    some (GoldilocksExt5.embed evals[0]!)
  else
    let r0 := point[0]!
    let half := evals.size / 2
    let rec firstFold (rem i : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | k + 1 =>
        let a := GoldilocksExt5.embed evals[2 * i]!
        let b := GoldilocksExt5.embed evals[2 * i + 1]!
        firstFold k (i + 1) (acc.push (foldPairExt5 r0 a b))
    let cur0 := firstFold half 0 (Array.emptyWithCapacity half)
    let rec go (rem idx : Nat) (cur : Array GoldilocksExt5) : Option GoldilocksExt5 :=
      match rem with
      | 0 => if cur.size == 1 then some cur[0]! else none
      | k + 1 =>
        match foldLsbOnce cur point[idx]! with
        | some next => go k (idx + 1) next
        | none => none
    go (point.size - 1) 1 cur0

/-- Build the LSB-first `2^point.size` equality table `eq(point, ·)`:
`table[i] = ∏_j ((1 - point[j]) if bit_j(i) = 0 else point[j])`. -/
def eqEvalTable (point : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  let rec pushScaled (src : Array GoldilocksExt5) (s : GoldilocksExt5)
      (rem i : Nat) (dst : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => dst
    | k + 1 => pushScaled src s k (i + 1) (dst.push (src[i]!.mul s))
  let rec go (rem idx : Nat) (tab : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => tab
    | k + 1 =>
      let r := point[idx]!
      let omr := GoldilocksExt5.one.sub r
      let len := tab.size
      let next := Array.emptyWithCapacity (len * 2)
      let next := pushScaled tab omr len 0 next
      let next := pushScaled tab r len 0 next
      go k (idx + 1) next
  go point.size 0 #[GoldilocksExt5.one]

/-- Odd-characteristic multilinear weight `powEval z point = ∏_j ((1 - point[j]) + point[j] * z^(2^j))`,
matching `Cryptix.CertiWHIR.univariateWeightEval` identically. -/
def powEval (z : GoldilocksExt5) (point : Array GoldilocksExt5) : GoldilocksExt5 :=
  let rec go (rem idx : Nat) (acc zp : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let sj := point[idx]!
      let term := (GoldilocksExt5.one.sub sj).add (sj.mul zp)
      go k (idx + 1) (acc.mul term) (zp.mul zp)
  go point.size 0 GoldilocksExt5.one z

/-- Accumulate `w[i] := w[i] + coeff * z^i` for `i = 0 .. w.size - 1` in place. -/
def addPowWeightTable (w : Array GoldilocksExt5) (coeff z : GoldilocksExt5) :
    Array GoldilocksExt5 :=
  if w.size == 0 || coeff == GoldilocksExt5.zero then
    w
  else
    let rec go (rem i : Nat) (cur : GoldilocksExt5) (arr : Array GoldilocksExt5) :
        Array GoldilocksExt5 :=
      match rem with
      | 0 => arr
      | k + 1 =>
        let wi := arr[i]!
        go k (i + 1) (cur.mul z) (arr.setIfInBounds i (wi.add cur))
    go w.size 0 coeff w

/-- Evaluate a base-field univariate polynomial `coeffs` at `x ∈ Goldilocks` (Horner's rule). -/
def hornerEvalBase (coeffs : Array Goldilocks) (x : Goldilocks) : Goldilocks :=
  let rec go (rem : Nat) (acc : Goldilocks) : Goldilocks :=
    match rem with
    | 0 => acc
    | i + 1 => go i ((acc.mul x).add coeffs[i]!)
  go coeffs.size Goldilocks.zero

/-- Evaluate an `Ext5` univariate polynomial `coeffs` at `x ∈ GoldilocksExt5` (Horner's rule). -/
def hornerEvalExt5 (coeffs : Array GoldilocksExt5) (x : GoldilocksExt5) : GoldilocksExt5 :=
  let rec go (rem : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | i + 1 => go i ((acc.mul x).add coeffs[i]!)
  go coeffs.size GoldilocksExt5.zero

/-- Inner product `∑_i embed(a[i]) * b[i]` in `GoldilocksExt5`. -/
def dotBaseExt5 (a : Array Goldilocks) (b : Array GoldilocksExt5) : Option GoldilocksExt5 :=
  if a.size != b.size then
    none
  else
    let rec go (rem i : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | k + 1 => go k (i + 1) (acc.add (scaleBaseExt5 a[i]! b[i]!))
    some (go a.size 0 GoldilocksExt5.zero)

/-- Inner product `∑_i a[i] * b[i]` in `GoldilocksExt5`. -/
def dotExt5Prod (a b : Array GoldilocksExt5) : Option GoldilocksExt5 :=
  if a.size != b.size then
    none
  else
    let rec go (rem i : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
      match rem with
      | 0 => acc
      | k + 1 => go k (i + 1) (acc.add (a[i]!.mul b[i]!))
    some (go a.size 0 GoldilocksExt5.zero)

/-! ## Self-contained Radix-2 Gentleman-Sande (DIF) Coset NTT (bit-reversed output) -/

/-- One butterfly block `[base .. base + 2*half)` of a base-field DIF NTT stage. -/
private def difBlockBase (twiddles : Array Goldilocks) (base half stride : Nat) :
    Nat → Nat → Array Goldilocks → Array Goldilocks
  | 0, _, arr => arr
  | rem + 1, j, arr =>
    let i0 := base + j
    let i1 := i0 + half
    let u := arr[i0]!
    let v := arr[i1]!
    let w := twiddles[j * stride]!
    let arr' := (arr.setIfInBounds i0 (u.add v)).setIfInBounds i1 ((u.sub v).mul w)
    difBlockBase twiddles base half stride rem (j + 1) arr'

/-- All `numBlocks` blocks of a single base-field DIF NTT stage. -/
private def difStageBase (twiddles : Array Goldilocks) (half step stride : Nat) :
    Nat → Nat → Array Goldilocks → Array Goldilocks
  | 0, _, arr => arr
  | rem + 1, base, arr =>
    let arr' := difBlockBase twiddles base half stride half 0 arr
    difStageBase twiddles half step stride rem (base + step) arr'

/-- In-place Radix-2 Gentleman-Sande (DIF) NTT over `Goldilocks`.
Given `arr` of length `2^logLen` in natural coefficient order and `twiddles`
with `twiddles[j] = ω_{2^logLen}^j` (`j < 2^(logLen - 1)`), returns `out` in
**bit-reversed evaluation order**: `out[idx] = ∑_i arr[i] · ω^{i · bitRev(idx, logLen)}`. -/
def difNttBase (arr : Array Goldilocks) (logLen : Nat) (twiddles : Array Goldilocks) :
    Array Goldilocks :=
  let rec go (rem stage : Nat) (cur : Array Goldilocks) : Array Goldilocks :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let half := 1 <<< (logLen - 1 - stage)
      let step := half <<< 1
      let stride := 1 <<< stage
      let numBlocks := 1 <<< stage
      let next := difStageBase twiddles half step stride numBlocks 0 cur
      go r (stage + 1) next
  go logLen 0 arr

/-- Scale `coeffs[i]` by `cosetPows[i] = g^i` and zero-pad to `domainLen`. -/
private def cosetShiftPadBase (coeffs : Array Goldilocks) (domainLen : Nat)
    (cosetPows : Array Goldilocks) : Array Goldilocks :=
  let n := coeffs.size
  let rec pushShifted (rem i : Nat) (acc : Array Goldilocks) : Array Goldilocks :=
    match rem with
    | 0 => acc
    | k + 1 => pushShifted k (i + 1) (acc.push (coeffs[i]!.mul cosetPows[i]!))
  let rec pushZeros (rem : Nat) (acc : Array Goldilocks) : Array Goldilocks :=
    match rem with
    | 0 => acc
    | k + 1 => pushZeros k (acc.push Goldilocks.zero)
  let acc0 := pushShifted n 0 (Array.emptyWithCapacity domainLen)
  pushZeros (domainLen - n) acc0

/-- Encode a single base-field polynomial (length `2^logN`) onto the multiplicative coset
`7 · ⟨ω_{2^(logN + logBlowup)}⟩` in bit-reversed row order. -/
def encodeBasePoly (coeffs : Array Goldilocks) (logN logBlowup : Nat) :
    Option (Array Goldilocks) :=
  let logDom := logN + logBlowup
  let n := 2 ^ logN
  if logDom > TwoAdicOps.twoAdicity Goldilocks || coeffs.size != n then
    none
  else
    let domainLen := 2 ^ logDom
    let cosetPows := powersBase Goldilocks.generator n
    let twiddles :=
      if logDom == 0 then #[]
      else powersBase (Goldilocks.twoAdicGenerator logDom) (domainLen / 2)
    let shifted := cosetShiftPadBase coeffs domainLen cosetPows
    some (difNttBase shifted logDom twiddles)

/-- Encode `cols` (each of length `2^logN`) onto `7 · ⟨ω_{2^(logN + logBlowup)}⟩`
in bit-reversed row order, sharing precomputed coset shift powers and NTT twiddles
across all columns. Returns column-major `#[col0Lde, col1Lde, ...]`. -/
def encodeBaseColumns (cols : Array (Array Goldilocks)) (logN logBlowup : Nat) :
    Option (Array (Array Goldilocks)) :=
  let logDom := logN + logBlowup
  let n := 2 ^ logN
  if cols.isEmpty || logDom > TwoAdicOps.twoAdicity Goldilocks then
    none
  else if !(cols.all (fun col => col.size == n)) then
    none
  else
    let domainLen := 2 ^ logDom
    let cosetPows := powersBase Goldilocks.generator n
    let twiddles :=
      if logDom == 0 then #[]
      else powersBase (Goldilocks.twoAdicGenerator logDom) (domainLen / 2)
    let rec go (rem idx : Nat) (acc : Array (Array Goldilocks)) :
        Array (Array Goldilocks) :=
      match rem with
      | 0 => acc
      | k + 1 =>
        let shifted := cosetShiftPadBase cols[idx]! domainLen cosetPows
        let lde := difNttBase shifted logDom twiddles
        go k (idx + 1) (acc.push lde)
    some (go cols.size 0 (Array.emptyWithCapacity cols.size))

/-- One butterfly block `[base .. base + 2*half)` of an `Ext5` DIF NTT stage using
base-field Goldilocks twiddles (`scaleBaseExt5`, 5 base muls per butterfly). -/
private def difBlockExt5 (twiddles : Array Goldilocks) (base half stride : Nat) :
    Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
  | 0, _, arr => arr
  | rem + 1, j, arr =>
    let i0 := base + j
    let i1 := i0 + half
    let u := arr[i0]!
    let v := arr[i1]!
    let w := twiddles[j * stride]!
    let arr' := (arr.setIfInBounds i0 (u.add v)).setIfInBounds i1 (scaleBaseExt5 w (u.sub v))
    difBlockExt5 twiddles base half stride rem (j + 1) arr'

/-- All `numBlocks` blocks of a single `Ext5` DIF NTT stage. -/
private def difStageExt5 (twiddles : Array Goldilocks) (half step stride : Nat) :
    Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
  | 0, _, arr => arr
  | rem + 1, base, arr =>
    let arr' := difBlockExt5 twiddles base half stride half 0 arr
    difStageExt5 twiddles half step stride rem (base + step) arr'

/-- In-place Radix-2 Gentleman-Sande (DIF) NTT over `GoldilocksExt5` using base-field
twiddles, outputting bit-reversed coset evaluations. -/
def difNttExt5 (arr : Array GoldilocksExt5) (logLen : Nat) (twiddles : Array Goldilocks) :
    Array GoldilocksExt5 :=
  let rec go (rem stage : Nat) (cur : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let half := 1 <<< (logLen - 1 - stage)
      let step := half <<< 1
      let stride := 1 <<< stage
      let numBlocks := 1 <<< stage
      let next := difStageExt5 twiddles half step stride numBlocks 0 cur
      go r (stage + 1) next
  go logLen 0 arr

/-- Scale `poly[i]` by `cosetPows[i] = g^i` and zero-pad to `domainLen`. -/
private def cosetShiftPadExt5 (poly : Array GoldilocksExt5) (domainLen : Nat)
    (cosetPows : Array Goldilocks) : Array GoldilocksExt5 :=
  let n := poly.size
  let rec pushShifted (rem i : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | k + 1 => pushShifted k (i + 1) (acc.push (scaleBaseExt5 cosetPows[i]! poly[i]!))
  let rec pushZeros (rem : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | k + 1 => pushZeros k (acc.push GoldilocksExt5.zero)
  let acc0 := pushShifted n 0 (Array.emptyWithCapacity domainLen)
  pushZeros (domainLen - n) acc0

/-- Encode a `GoldilocksExt5` polynomial (length `2^logM`) onto the multiplicative coset
`7 · ⟨ω_{2^(logM + logBlowup)}⟩` in bit-reversed row order, matching Rust
`whir_prover::whir::encode_ext5_poly` bit-for-bit. -/
def encodeExt5Poly (poly : Array GoldilocksExt5) (logM logBlowup : Nat) :
    Option (Array GoldilocksExt5) :=
  let logDom := logM + logBlowup
  let n := 2 ^ logM
  if logDom > TwoAdicOps.twoAdicity Goldilocks || poly.size != n then
    none
  else
    let domainLen := 2 ^ logDom
    let cosetPows := powersBase Goldilocks.generator n
    let twiddles :=
      if logDom == 0 then #[]
      else powersBase (Goldilocks.twoAdicGenerator logDom) (domainLen / 2)
    let shifted := cosetShiftPadExt5 poly domainLen cosetPows
    some (difNttExt5 shifted logDom twiddles)

end Cryptix.CertiWHIR.Prover
