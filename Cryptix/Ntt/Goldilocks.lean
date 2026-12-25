import Cryptix.CertiFRI.Bits
import Cryptix.CertiFRI.P3.Goldilocks
import Cryptix.CertiFRI.P3.GoldilocksExt5

/-!
# Goldilocks Radix-2 DIF/DIT NTT, Coset LDE & `Fp^5` Extension Polynomial Ops

Pure-Lean (`Init`-only, zero Mathlib, zero `partial`, zero FFI) radix-2 in-place
DIF/DIT Number-Theoretic Transform, coset Low-Degree Extension (LDE), and
`GoldilocksExt5` (`Fp[X] / (X^5 - 3)`) polynomial operations over the Goldilocks
field `p = 2^64 - 2^32 + 1`.

## Design for `IxCC` AVX-512 Leaf Lowering

* All hot loops operate directly on flat `Array UInt64` buffers with canonical
  representatives `< P64 = 0xFFFFFFFF00000001`, using `Array.setIfInBounds` and
  `Array.getD` (zero `String` panics, zero closures, zero typeclass dispatch,
  strictly structural recursion).
* Stages with `half ≥ 8` execute unrolled 8-way butterfly blocks
  (`ditButterfly8Way`, `difButterfly8Way`), matching the 8-lane `zmm` layout of
  `IxCC`'s `goldilocks_butterfly_8way_zmm` leaf kernel.
* `nttDifBitRevInPlace` (natural coefficients → bit-reversed evaluations) and
  `inttBitRevInPlace` (bit-reversed evaluations → natural coefficients) are
  exact inverses with **zero** bit-reversal permutation passes, matching
  Plonky3 / `Cryptix.CertiFRI` bit-reversed coset LDE layout directly.
* `Fp^5` NTT/INTT stores `N` quintic-extension elements in a flat `5 * N`
  `Array UInt64` (`[c0, c1, c2, c3, c4]` per element) and scales by base-field
  twiddles in 5 `UInt64` multiplies per element.
-/

namespace Cryptix.Ntt.Goldilocks

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3

/-! ## Canonical Raw `UInt64` Goldilocks Arithmetic -/

/-- Goldilocks modulus `p = 2^64 - 2^32 + 1`. -/
def P64 : UInt64 := 0xFFFFFFFF00000001

/-- `ε = 2^64 - p = 2^32 - 1`. -/
def EPS : UInt64 := 0xFFFFFFFF

/-- Multiplicative coset shift `s = 7` (matching `Goldilocks.generator`). -/
def COSET_SHIFT : UInt64 := 7

local notation "P64L" => (0xFFFFFFFF00000001 : UInt64)
local notation "EPSL" => (0xFFFFFFFF : UInt64)

/-- Canonicalize any `UInt64` word into `[0, p)`. -/
@[inline] def glCanon (x : UInt64) : UInt64 :=
  if x < P64L then x else x - P64L

theorem glCanon_lt (x : UInt64) : glCanon x < P64 := by
  unfold glCanon P64
  split
  · assumption
  · next h => exact Goldilocks.sub_order_lt h

theorem glCanon_eq_ofUInt64 (x : UInt64) : glCanon x = (Goldilocks.ofUInt64 x).val := by
  unfold glCanon Goldilocks.ofUInt64
  by_cases h : x < P64L
  · simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

/-- Canonical addition `(a + b) mod p` on canonical inputs `a, b < p`. -/
@[inline] def glAdd (a b : UInt64) : UInt64 :=
  let nb := P64L - b
  if nb ≤ a then glCanon (a - nb) else glCanon (a + b)

/-- Canonical subtraction `(a - b) mod p` on canonical inputs `a, b < p`. -/
@[inline] def glSub (a b : UInt64) : UInt64 :=
  if b ≤ a then glCanon (a - b) else glCanon (a + (P64L - b))

/-- Canonical negation `(-a) mod p` on canonical input `a < p`. -/
@[inline] def glNeg (a : UInt64) : UInt64 :=
  glCanon (P64L - a)

/-- Reduce a 128-bit value `hi * 2^64 + lo` modulo `p = 2^64 - 2^32 + 1`. -/
@[inline] def glReduce128 (hi lo : UInt64) : UInt64 :=
  let hh := hi >>> 32
  let hl := hi &&& EPSL
  let t0 := if lo < hh then lo - hh - EPSL else lo - hh
  let t1 := hl * EPSL
  let t2 := t0 + t1
  glCanon (if t2 < t1 then t2 + EPSL else t2)

/-- Canonical multiplication `(a * b) mod p`. -/
@[inline] def glMul (a b : UInt64) : UInt64 :=
  glReduce128 (Goldilocks.mulHigh a b) (a * b)

private theorem glAdd_aux (a b nb : UInt64) :
    (if nb ≤ a then glCanon (a - nb) else glCanon (a + b)) =
    (if nb ≤ a then Goldilocks.ofUInt64 (a - nb) else Goldilocks.ofUInt64 (a + b)).val := by
  by_cases h : nb ≤ a
  · rw [ite_eq_left h, ite_eq_left h]; exact glCanon_eq_ofUInt64 _
  · rw [ite_eq_right h, ite_eq_right h]; exact glCanon_eq_ofUInt64 _

theorem glAdd_eq_val (a b : Goldilocks) :
    glAdd a.val b.val = (a.add b).val :=
  glAdd_aux a.val b.val (P64L - b.val)

theorem glSub_eq_val (a b : Goldilocks) :
    glSub a.val b.val = (a.sub b).val := by
  unfold glSub Goldilocks.sub
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_left h, ite_eq_left h]; exact glCanon_eq_ofUInt64 _
  · rw [ite_eq_right h, ite_eq_right h]; exact glCanon_eq_ofUInt64 _

theorem glNeg_eq_val (a : Goldilocks) :
    glNeg a.val = a.neg.val :=
  glCanon_eq_ofUInt64 (P64L - a.val)

theorem glMul_eq_val (a b : Goldilocks) :
    glMul a.val b.val = (a.mul b).val := by
  unfold glMul glReduce128 Goldilocks.mul Goldilocks.reduce128
  exact glCanon_eq_ofUInt64 _

/-- Repeated squaring `x ^ (2^k) mod p` (structurally recursive, zero `WellFounded.fix`). -/
def glSqPow : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x => glSqPow k (glMul x x)

/-- Canonical multiplicative inverse `a⁻¹ = a^(p - 2) mod p` (`0⁻¹ = 0`) via
Plonky3's branchless 73-mul Fermat addition chain for `p - 2 = 0xFFFFFFFEFFFFFFFF`
(`(2^31 - 1) · 2^33 + (2^32 - 1)`). Zero `WellFounded.fix`, 100% straight-line
for `IxCC` lowering! -/
def glInv (a : UInt64) : UInt64 :=
  let t1 := glCanon a
  let t2 := glMul (glMul t1 t1) t1          -- a^(2^2 - 1)
  let t3 := glMul (glMul t2 t2) t1          -- a^(2^3 - 1)
  let t6 := glMul (glSqPow 3 t3) t3         -- a^(2^6 - 1)
  let t12 := glMul (glSqPow 6 t6) t6        -- a^(2^12 - 1)
  let t24 := glMul (glSqPow 12 t12) t12     -- a^(2^24 - 1)
  let t30 := glMul (glSqPow 6 t24) t6       -- a^(2^30 - 1)
  let t31 := glMul (glMul t30 t30) t1       -- a^(2^31 - 1)
  let t32 := glMul (glMul t31 t31) t1       -- a^(2^32 - 1)
  glMul (glSqPow 33 t31) t32

/-- Exponentiation `base ^ exp mod p` by binary squaring (`bits` bits). -/
def glPowBits (base : UInt64) : Nat → Nat → UInt64
  | 0, _ => 1
  | bits + 1, exp =>
    let half := glPowBits base bits (exp / 2)
    let sq := glMul half half
    if exp % 2 = 0 then sq else glMul sq base

/-- Exponentiation `base ^ exp mod p`. -/
def glPow (base : UInt64) (exp : Nat) : UInt64 :=
  glPowBits (glCanon base) (Nat.log2 exp + 1) exp

/-- Convert a canonical `UInt64` word into `Goldilocks`. -/
@[inline] def toGoldilocks (x : UInt64) : Goldilocks :=
  Goldilocks.ofUInt64 x

/-- Primitive `2^bits`-th root of unity in Goldilocks (`bits ≤ 32`). -/
@[inline] def twoAdicGen (bits : Nat) : UInt64 :=
  (Goldilocks.twoAdicGenerator bits).val

/-- Inverse primitive `2^bits`-th root of unity `ω_{2^bits}⁻¹`. -/
@[inline] def twoAdicInvGen (bits : Nat) : UInt64 :=
  glInv (twoAdicGen bits)

/-- Powers `[1, g, g^2, ..., g^(n-1)]` as a flat `Array UInt64`. -/
def powersU64 (g : UInt64) (n : Nat) : Array UInt64 :=
  go n 1 (Array.mkEmpty n)
where
  go : Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, acc => acc
    | k + 1, cur, acc => go k (glMul cur g) (acc.push cur)

theorem powersU64_size (g : UInt64) (n : Nat) : (powersU64 g n).size = n := by
  unfold powersU64
  suffices ∀ (k : Nat) (cur : UInt64) (acc : Array UInt64),
      (powersU64.go g k cur acc).size = acc.size + k by
    simpa using this n 1 (Array.mkEmpty n)
  intro k
  induction k with
  | zero => intro cur acc; simp [powersU64.go]
  | succ k ih =>
    intro cur acc
    simp only [powersU64.go, ih, Array.size_push]
    omega

/-- Montgomery batch inversion of `xs : Array UInt64` in `3n` multiplies + `1`
field inversion. Falls back to element-wise inversion if any entry is `0`. -/
def glBatchInv (xs : Array UInt64) : Array UInt64 :=
  let n := xs.size
  if n == 0 then #[]
  else
    let pre := buildPrefix xs n 0 1 (Array.mkEmpty (n + 1))
    let total := pre.getD n 0
    if total == 0 then
      mapInv xs n 0 (Array.mkEmpty n)
    else
      let invAll := glInv total
      let out := Array.replicate n (0 : UInt64)
      backPass xs pre n invAll out
where
  buildPrefix (xs : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, acc, pre => pre.push acc
    | rem + 1, idx, acc, pre =>
      buildPrefix xs rem (idx + 1) (glMul acc (xs.getD idx 0)) (pre.push acc)
  mapInv (xs : Array UInt64) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, out => out
    | rem + 1, idx, out => mapInv xs rem (idx + 1) (out.push (glInv (xs.getD idx 0)))
  backPass (xs pre : Array UInt64) : Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, out => out
    | idx + 1, runningInv, out =>
      let res := glMul runningInv (pre.getD idx 0)
      let nextInv := glMul runningInv (xs.getD idx 0)
      backPass xs pre idx nextInv (out.setIfInBounds idx res)

/-! ## Bit-Reversal Permutation -/

/-- In-place bit-reversal permutation of `a[0 .. 2^logN - 1]`. -/
def bitRevPermuteInPlace (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  let n := 1 <<< logN
  go logN n 0 a
where
  go (logN : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, i, arr =>
      let j := reverseBitsLen i logN
      if i < j then
        let vi := arr.getD i 0
        let vj := arr.getD j 0
        let arr := arr.setIfInBounds i vj
        let arr := arr.setIfInBounds j vi
        go logN rem (i + 1) arr
      else
        go logN rem (i + 1) arr

theorem bitRevPermuteInPlace_size (a : Array UInt64) (logN : Nat) :
    (bitRevPermuteInPlace a logN).size = a.size := by
  unfold bitRevPermuteInPlace
  suffices ∀ (rem i : Nat) (arr : Array UInt64),
      (bitRevPermuteInPlace.go logN rem i arr).size = arr.size from
    this (1 <<< logN) 0 a
  intro rem
  induction rem with
  | zero => intro i arr; rfl
  | succ rem ih =>
    intro i arr
    unfold bitRevPermuteInPlace.go
    dsimp only
    split
    · rw [ih]; simp [Array.size_setIfInBounds]
    · exact ih _ _

/-! ## Radix-2 Butterflies (8-Way AVX-512-Structured & Scalar) -/

/-- Single DIT (Cooley-Tukey) butterfly at `(idx0, idx1)` with twiddle `w`:
`(u, v) ↦ (u + w·v, u - w·v)`. -/
@[inline] def ditButterfly1 (a : Array UInt64) (idx0 idx1 : Nat) (w : UInt64) : Array UInt64 :=
  let u := a.getD idx0 0
  let v := a.getD idx1 0
  let t := glMul w v
  (a.setIfInBounds idx0 (glAdd u t)).setIfInBounds idx1 (glSub u t)

/-- Unrolled 8-way DIT butterfly block at `base0 .. base0+7` and `base1 .. base1+7`,
matching `IxCC`'s `goldilocks_butterfly_8way_zmm` 8-lane `zmm` leaf kernel. -/
@[inline] def ditButterfly8Way (a tw : Array UInt64) (base0 base1 twOff : Nat) : Array UInt64 :=
  let t0 := glMul (tw.getD twOff 0) (a.getD base1 0)
  let t1 := glMul (tw.getD (twOff + 1) 0) (a.getD (base1 + 1) 0)
  let t2 := glMul (tw.getD (twOff + 2) 0) (a.getD (base1 + 2) 0)
  let t3 := glMul (tw.getD (twOff + 3) 0) (a.getD (base1 + 3) 0)
  let t4 := glMul (tw.getD (twOff + 4) 0) (a.getD (base1 + 4) 0)
  let t5 := glMul (tw.getD (twOff + 5) 0) (a.getD (base1 + 5) 0)
  let t6 := glMul (tw.getD (twOff + 6) 0) (a.getD (base1 + 6) 0)
  let t7 := glMul (tw.getD (twOff + 7) 0) (a.getD (base1 + 7) 0)
  let u0 := a.getD base0 0
  let u1 := a.getD (base0 + 1) 0
  let u2 := a.getD (base0 + 2) 0
  let u3 := a.getD (base0 + 3) 0
  let u4 := a.getD (base0 + 4) 0
  let u5 := a.getD (base0 + 5) 0
  let u6 := a.getD (base0 + 6) 0
  let u7 := a.getD (base0 + 7) 0
  let a := a.setIfInBounds base0 (glAdd u0 t0)
  let a := a.setIfInBounds (base0 + 1) (glAdd u1 t1)
  let a := a.setIfInBounds (base0 + 2) (glAdd u2 t2)
  let a := a.setIfInBounds (base0 + 3) (glAdd u3 t3)
  let a := a.setIfInBounds (base0 + 4) (glAdd u4 t4)
  let a := a.setIfInBounds (base0 + 5) (glAdd u5 t5)
  let a := a.setIfInBounds (base0 + 6) (glAdd u6 t6)
  let a := a.setIfInBounds (base0 + 7) (glAdd u7 t7)
  let a := a.setIfInBounds base1 (glSub u0 t0)
  let a := a.setIfInBounds (base1 + 1) (glSub u1 t1)
  let a := a.setIfInBounds (base1 + 2) (glSub u2 t2)
  let a := a.setIfInBounds (base1 + 3) (glSub u3 t3)
  let a := a.setIfInBounds (base1 + 4) (glSub u4 t4)
  let a := a.setIfInBounds (base1 + 5) (glSub u5 t5)
  let a := a.setIfInBounds (base1 + 6) (glSub u6 t6)
  a.setIfInBounds (base1 + 7) (glSub u7 t7)

/-- Single DIF (Gentleman-Sande) butterfly at `(idx0, idx1)` with twiddle `w`:
`(u, v) ↦ (u + v, (u - v)·w)`. -/
@[inline] def difButterfly1 (a : Array UInt64) (idx0 idx1 : Nat) (w : UInt64) : Array UInt64 :=
  let u := a.getD idx0 0
  let v := a.getD idx1 0
  (a.setIfInBounds idx0 (glAdd u v)).setIfInBounds idx1 (glMul (glSub u v) w)

/-- Unrolled 8-way DIF butterfly block at `base0 .. base0+7` and `base1 .. base1+7`,
matching `IxCC`'s `goldilocks_butterfly_8way_zmm` 8-lane `zmm` leaf kernel. -/
@[inline] def difButterfly8Way (a tw : Array UInt64) (base0 base1 twOff : Nat) : Array UInt64 :=
  let u0 := a.getD base0 0
  let u1 := a.getD (base0 + 1) 0
  let u2 := a.getD (base0 + 2) 0
  let u3 := a.getD (base0 + 3) 0
  let u4 := a.getD (base0 + 4) 0
  let u5 := a.getD (base0 + 5) 0
  let u6 := a.getD (base0 + 6) 0
  let u7 := a.getD (base0 + 7) 0
  let v0 := a.getD base1 0
  let v1 := a.getD (base1 + 1) 0
  let v2 := a.getD (base1 + 2) 0
  let v3 := a.getD (base1 + 3) 0
  let v4 := a.getD (base1 + 4) 0
  let v5 := a.getD (base1 + 5) 0
  let v6 := a.getD (base1 + 6) 0
  let v7 := a.getD (base1 + 7) 0
  let a := a.setIfInBounds base0 (glAdd u0 v0)
  let a := a.setIfInBounds (base0 + 1) (glAdd u1 v1)
  let a := a.setIfInBounds (base0 + 2) (glAdd u2 v2)
  let a := a.setIfInBounds (base0 + 3) (glAdd u3 v3)
  let a := a.setIfInBounds (base0 + 4) (glAdd u4 v4)
  let a := a.setIfInBounds (base0 + 5) (glAdd u5 v5)
  let a := a.setIfInBounds (base0 + 6) (glAdd u6 v6)
  let a := a.setIfInBounds (base0 + 7) (glAdd u7 v7)
  let a := a.setIfInBounds base1 (glMul (glSub u0 v0) (tw.getD twOff 0))
  let a := a.setIfInBounds (base1 + 1) (glMul (glSub u1 v1) (tw.getD (twOff + 1) 0))
  let a := a.setIfInBounds (base1 + 2) (glMul (glSub u2 v2) (tw.getD (twOff + 2) 0))
  let a := a.setIfInBounds (base1 + 3) (glMul (glSub u3 v3) (tw.getD (twOff + 3) 0))
  let a := a.setIfInBounds (base1 + 4) (glMul (glSub u4 v4) (tw.getD (twOff + 4) 0))
  let a := a.setIfInBounds (base1 + 5) (glMul (glSub u5 v5) (tw.getD (twOff + 5) 0))
  let a := a.setIfInBounds (base1 + 6) (glMul (glSub u6 v6) (tw.getD (twOff + 6) 0))
  a.setIfInBounds (base1 + 7) (glMul (glSub u7 v7) (tw.getD (twOff + 7) 0))

/-! ## Radix-2 DIT and DIF NTT Core Passes -/

/-- Run one DIT stage with half-stride `half = 2^stage` over `numBlocks` blocks
of size `2 * half` using precomputed twiddles `tw[0 .. half-1]`. -/
def ditStage (a tw : Array UInt64) (half numBlocks : Nat) : Array UInt64 :=
  let step := 2 * half
  blocksLoop tw half step numBlocks 0 a
where
  innerScalar (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      innerScalar tw base half rem (j + 1)
        (ditButterfly1 arr (base + j) (base + j + half) (tw.getD j 0))
  inner8Way (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      inner8Way tw base half rem (j + 8)
        (ditButterfly8Way arr tw (base + j) (base + j + half) j)
  blocksLoop (tw : Array UInt64) (half step : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, base, arr =>
      let arr' :=
        if half ≥ 8 then inner8Way tw base half (half / 8) 0 arr
        else innerScalar tw base half half 0 arr
      blocksLoop tw half step rem (base + step) arr'

/-- Run one DIF stage with half-stride `half = 2^stage` over `numBlocks` blocks
of size `2 * half` using precomputed twiddles `tw[0 .. half-1]`. -/
def difStage (a tw : Array UInt64) (half numBlocks : Nat) : Array UInt64 :=
  let step := 2 * half
  blocksLoop tw half step numBlocks 0 a
where
  innerScalar (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      innerScalar tw base half rem (j + 1)
        (difButterfly1 arr (base + j) (base + j + half) (tw.getD j 0))
  inner8Way (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      inner8Way tw base half rem (j + 8)
        (difButterfly8Way arr tw (base + j) (base + j + half) j)
  blocksLoop (tw : Array UInt64) (half step : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, base, arr =>
      let arr' :=
        if half ≥ 8 then inner8Way tw base half (half / 8) 0 arr
        else innerScalar tw base half half 0 arr
      blocksLoop tw half step rem (base + step) arr'

/-- Run all `logN` DIT stages (`stage = 0 .. logN - 1`) in-place, without
bit-reversing the input. If `inv = false` uses forward roots `ω`, else `ω⁻¹`. -/
def nttDitCore (a : Array UInt64) (logN : Nat) (inv : Bool) : Array UInt64 :=
  stagesLoop logN inv logN 0 a
where
  stagesLoop (logN : Nat) (inv : Bool) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, stage, arr =>
      let half := 1 <<< stage
      let numBlocks := 1 <<< (logN - 1 - stage)
      let root := if inv then twoAdicInvGen (stage + 1) else twoAdicGen (stage + 1)
      let tw := powersU64 root half
      let arr' := ditStage arr tw half numBlocks
      stagesLoop logN inv rem (stage + 1) arr'

/-- Run all `logN` DIF stages (`stage = logN - 1` down to `0`) in-place, without
bit-reversing the output. If `inv = false` uses forward roots `ω`, else `ω⁻¹`. -/
def nttDifCore (a : Array UInt64) (logN : Nat) (inv : Bool) : Array UInt64 :=
  stagesLoop logN inv logN a
where
  stagesLoop (logN : Nat) (inv : Bool) : Nat → Array UInt64 → Array UInt64
    | 0, arr => arr
    | rem + 1, arr =>
      let stage := rem
      let half := 1 <<< stage
      let numBlocks := 1 <<< (logN - 1 - stage)
      let root := if inv then twoAdicInvGen (stage + 1) else twoAdicGen (stage + 1)
      let tw := powersU64 root half
      let arr' := difStage arr tw half numBlocks
      stagesLoop logN inv rem arr'

/-- Scale every entry of `a` by `factor` in-place. -/
def scaleInPlace (a : Array UInt64) (factor : UInt64) : Array UInt64 :=
  go factor a.size 0 a
where
  go (factor : UInt64) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, idx, arr =>
      go factor rem (idx + 1) (arr.setIfInBounds idx (glMul (arr.getD idx 0) factor))

/-- **Forward radix-2 DIT NTT (natural → natural order):**
Given coefficients `a[0 .. 2^logN - 1]`, returns evaluations
`out[k] = ∑_{i} a[i] · ω^{i·k}` for `ω = twoAdicGen logN`. -/
def nttInPlace (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  nttDitCore (bitRevPermuteInPlace a logN) logN false

/-- **Forward radix-2 DIF NTT (natural → bit-reversed order, zero bit-reversal):**
Given coefficients `a[0 .. 2^logN - 1]`, returns evaluations in bit-reversed
order `out[r] = ∑_{i} a[i] · ω^{i · bitrev(r)}`. -/
def nttDifBitRevInPlace (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  nttDifCore a logN false

/-- **Forward radix-2 DIF NTT (natural → natural order):**
Identical to `nttInPlace`, via DIF followed by bit-reversal. -/
def nttDifNaturalInPlace (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  bitRevPermuteInPlace (nttDifCore a logN false) logN

/-- **Inverse radix-2 NTT (natural evaluations → natural coefficients):**
Exact inverse of `nttInPlace`. -/
def inttInPlace (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  let nInv := glInv (1 <<< logN).toUInt64
  scaleInPlace (bitRevPermuteInPlace (nttDifCore a logN true) logN) nInv

/-- **Inverse radix-2 DIT NTT (bit-reversed evaluations → natural coefficients,
zero bit-reversal):** Exact inverse of `nttDifBitRevInPlace`. -/
def inttBitRevInPlace (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  let nInv := glInv (1 <<< logN).toUInt64
  scaleInPlace (nttDitCore a logN true) nInv

/-! ## Coset Low-Degree Extension (LDE) -/

/-- Scale polynomial coefficients `c[0 .. degLen - 1]` by `shift^i` and zero-pad
to `targetLen = 2^logTarget`. -/
def scaleByShiftAndPad (coeffs : Array UInt64) (shift : UInt64) (targetLen : Nat) : Array UInt64 :=
  let degLen := min coeffs.size targetLen
  let out := Array.replicate targetLen (0 : UInt64)
  go coeffs shift degLen 0 1 out
where
  go (coeffs : Array UInt64) (shift : UInt64) :
      Nat → Nat → UInt64 → Array UInt64 → Array UInt64
    | 0, _, _, out => out
    | rem + 1, i, sPow, out =>
      let v := glMul (coeffs.getD i 0) sPow
      go coeffs shift rem (i + 1) (glMul sPow shift) (out.setIfInBounds i v)

/-- **Coset LDE from polynomial coefficients (bit-reversed output, zero bit-rev):**
Given `coeffs` of degree `< 2^logDeg`, computes evaluations on `shift · ⟨ω_h⟩`
(`h = logDeg + logBlowup`) in bit-reversed order:
`out[j] = P(shift · ω_h ^ reverseBitsLen j h)`. -/
def cosetLdeFromCoeffsBitRev (coeffs : Array UInt64) (logTarget : Nat)
    (shift : UInt64 := COSET_SHIFT) : Array UInt64 :=
  let padded := scaleByShiftAndPad coeffs shift (1 <<< logTarget)
  nttDifBitRevInPlace padded logTarget

/-- **Coset LDE from polynomial coefficients (natural output):**
`out[e] = P(shift · ω_h ^ e)`. -/
def cosetLdeFromCoeffsNatural (coeffs : Array UInt64) (logTarget : Nat)
    (shift : UInt64 := COSET_SHIFT) : Array UInt64 :=
  let padded := scaleByShiftAndPad coeffs shift (1 <<< logTarget)
  nttInPlace padded logTarget

/-- **Coset LDE from subgroup evaluations (bit-reversed output):**
Given values `v[r] = P(ω_{logDeg}^r)` for `r < 2^logDeg`, interpolates `P` via
`inttInPlace` and evaluates on the coset `shift · ⟨ω_{logDeg + logBlowup}⟩` in
bit-reversed order, matching `Cryptix.CertiFRI.Fri.cosetPoint` and
`Cryptix.CertiFRI.P3.FixedKeygen.cosetPoint`. -/
def cosetLdeBitRev (evals : Array UInt64) (logDeg logBlowup : Nat)
    (shift : UInt64 := COSET_SHIFT) : Array UInt64 :=
  let coeffs := inttInPlace evals logDeg
  cosetLdeFromCoeffsBitRev coeffs (logDeg + logBlowup) shift

/-- **Coset LDE from subgroup evaluations (natural output):** -/
def cosetLdeNatural (evals : Array UInt64) (logDeg logBlowup : Nat)
    (shift : UInt64 := COSET_SHIFT) : Array UInt64 :=
  let coeffs := inttInPlace evals logDeg
  cosetLdeFromCoeffsNatural coeffs (logDeg + logBlowup) shift

/-- **ZK degree-doubling polynomial blinding:**
Given polynomial coefficients `c[0 .. N-1]` (`N = 2^logDeg`) and uniform random
blinding coefficients `b[0 .. N-1]`, returns the `2N` coefficients of
`T(X) = P(X) + (X^N - 1) · B(X)`.
On the trace subgroup `⟨ω_logDeg⟩`, `X^N - 1 = 0`, so `T(ω^r) = P(ω^r)`
identically on every trace row, while `deg(T) < 2N`. -/
def blindPolyCoeffs (coeffs blind : Array UInt64) (logDeg : Nat) : Array UInt64 :=
  let n := 1 <<< logDeg
  let out := Array.replicate (2 * n) (0 : UInt64)
  go coeffs blind n n 0 out
where
  go (coeffs blind : Array UInt64) (n : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, out => out
    | rem + 1, i, out =>
      let ci := coeffs.getD i 0
      let bi := blind.getD i 0
      let out := out.setIfInBounds i (glSub ci bi)
      let out := out.setIfInBounds (n + i) bi
      go coeffs blind n rem (i + 1) out

/-! ## Direct Polynomial Evaluation & Algebraic Checks -/

/-- Evaluate base-field polynomial `coeffs` (lowest degree first) at `x : UInt64`
by Horner's rule. -/
def evalPolyU64 (coeffs : Array UInt64) (x : UInt64) : UInt64 :=
  go coeffs x coeffs.size 0
where
  go (coeffs : Array UInt64) (x : UInt64) : Nat → UInt64 → UInt64
    | 0, acc => acc
    | i + 1, acc => go coeffs x i (glAdd (glMul acc x) (coeffs.getD i 0))

/-- Naive `O(N^2)` DFT specification `out[k] = ∑_i a[i] · ω^{i·k}` for testing
exact algebraic equivalence of `nttInPlace` and `nttDifBitRevInPlace`. -/
def dftSpec (a : Array UInt64) (logN : Nat) : Array UInt64 :=
  let n := 1 <<< logN
  let ω := twoAdicGen logN
  let ωPows := powersU64 ω n
  go a ωPows n n 0 (Array.mkEmpty n)
where
  go (a ωPows : Array UInt64) (n : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, out => out
    | rem + 1, k, out =>
      go a ωPows n rem (k + 1) (out.push (evalPolyU64 a (ωPows.getD k 0)))

/-- Executable round-trip check `inttInPlace (nttInPlace a logN) logN == a`. -/
def nttInttRoundtripCheck (a : Array UInt64) (logN : Nat) : Bool :=
  let fwd := nttInPlace a logN
  let back := inttInPlace fwd logN
  let dif := nttDifBitRevInPlace a logN
  let backDif := inttBitRevInPlace dif logN
  back == a && backDif == a && bitRevPermuteInPlace dif logN == fwd

/-- Executable linearity check: `NTT(α·a + β·b) == α·NTT(a) + β·NTT(b)`. -/
def nttLinearityCheck (a b : Array UInt64) (alpha beta : UInt64) (logN : Nat) : Bool :=
  let n := 1 <<< logN
  let comb := Array.ofFn (n := n) fun i =>
    glAdd (glMul alpha (a.getD i.val 0)) (glMul beta (b.getD i.val 0))
  let lhs := nttInPlace comb logN
  let fa := nttInPlace a logN
  let fb := nttInPlace b logN
  let rhs := Array.ofFn (n := n) fun i =>
    glAdd (glMul alpha (fa.getD i.val 0)) (glMul beta (fb.getD i.val 0))
  lhs == rhs

/-- Executable coset LDE parity check against direct Horner evaluation on every
bit-reversed coset point `shift · ω_h ^ reverseBitsLen j h`. -/
def cosetLdeParityCheck (evals : Array UInt64) (logDeg logBlowup : Nat)
    (shift : UInt64 := COSET_SHIFT) : Bool :=
  let coeffs := inttInPlace evals logDeg
  let lde := cosetLdeBitRev evals logDeg logBlowup shift
  let h := logDeg + logBlowup
  let m := 1 <<< h
  let ω := twoAdicGen h
  let ωPows := powersU64 ω m
  go coeffs lde ωPows shift h m 0
where
  go (coeffs lde ωPows : Array UInt64) (shift : UInt64) (h : Nat) : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, j =>
      let pt := glMul shift (ωPows.getD (reverseBitsLen j h) 0)
      let expected := evalPolyU64 coeffs pt
      if lde.getD j 0 == expected then
        go coeffs lde ωPows shift h rem (j + 1)
      else
        false

/-! ## Raw `Fp^5` (`X^5 - 3`) Extension Arithmetic & Polynomial Ops -/

/-- Flat unboxed `GoldilocksExt5` (`c0 + c1·X + c2·X^2 + c3·X^3 + c4·X^4`, `X^5 = 3`). -/
structure Ext5U64 where
  c0 : UInt64
  c1 : UInt64
  c2 : UInt64
  c3 : UInt64
  c4 : UInt64
  deriving DecidableEq, Inhabited, Repr

namespace Ext5U64

def zero : Ext5U64 := ⟨0, 0, 0, 0, 0⟩
def one : Ext5U64 := ⟨1, 0, 0, 0, 0⟩

@[inline] def embed (a : UInt64) : Ext5U64 := ⟨glCanon a, 0, 0, 0, 0⟩

@[inline] def ofExt5 (e : GoldilocksExt5) : Ext5U64 :=
  ⟨e.c0.val, e.c1.val, e.c2.val, e.c3.val, e.c4.val⟩

@[inline] def toExt5 (e : Ext5U64) : GoldilocksExt5 :=
  ⟨toGoldilocks e.c0, toGoldilocks e.c1, toGoldilocks e.c2, toGoldilocks e.c3, toGoldilocks e.c4⟩

theorem toExt5_ofExt5 (e : GoldilocksExt5) : (ofExt5 e).toExt5 = e := by
  cases e with
  | mk c0 c1 c2 c3 c4 =>
    unfold ofExt5 toExt5 toGoldilocks Goldilocks.ofUInt64
    simp only [c0.canonical, c1.canonical, c2.canonical, c3.canonical, c4.canonical, ↓reduceDIte]

@[inline] def add (a b : Ext5U64) : Ext5U64 :=
  ⟨glAdd a.c0 b.c0, glAdd a.c1 b.c1, glAdd a.c2 b.c2, glAdd a.c3 b.c3, glAdd a.c4 b.c4⟩

@[inline] def sub (a b : Ext5U64) : Ext5U64 :=
  ⟨glSub a.c0 b.c0, glSub a.c1 b.c1, glSub a.c2 b.c2, glSub a.c3 b.c3, glSub a.c4 b.c4⟩

@[inline] def neg (a : Ext5U64) : Ext5U64 :=
  ⟨glNeg a.c0, glNeg a.c1, glNeg a.c2, glNeg a.c3, glNeg a.c4⟩

/-- Scale an `Fp^5` element by a base-field element `s` (5 scalar multiplies). -/
@[inline] def scaleBase (s : UInt64) (a : Ext5U64) : Ext5U64 :=
  ⟨glMul s a.c0, glMul s a.c1, glMul s a.c2, glMul s a.c3, glMul s a.c4⟩

/-- Multiplication in `Fp[X] / (X^5 - 3)` (`W = 3`). -/
@[inline] def mul (a b : Ext5U64) : Ext5U64 :=
  let s0 := glMul a.c0 b.c0
  let s1 := glAdd (glMul a.c0 b.c1) (glMul a.c1 b.c0)
  let s2 := glAdd (glAdd (glMul a.c0 b.c2) (glMul a.c1 b.c1)) (glMul a.c2 b.c0)
  let s3 := glAdd (glAdd (glAdd (glMul a.c0 b.c3) (glMul a.c1 b.c2)) (glMul a.c2 b.c1))
    (glMul a.c3 b.c0)
  let s4 := glAdd (glAdd (glAdd (glAdd (glMul a.c0 b.c4) (glMul a.c1 b.c3)) (glMul a.c2 b.c2))
    (glMul a.c3 b.c1)) (glMul a.c4 b.c0)
  let s5 := glAdd (glAdd (glAdd (glMul a.c1 b.c4) (glMul a.c2 b.c3)) (glMul a.c3 b.c2))
    (glMul a.c4 b.c1)
  let s6 := glAdd (glAdd (glMul a.c2 b.c4) (glMul a.c3 b.c3)) (glMul a.c4 b.c2)
  let s7 := glAdd (glMul a.c3 b.c4) (glMul a.c4 b.c3)
  let s8 := glMul a.c4 b.c4
  ⟨glAdd s0 (glMul 3 s5), glAdd s1 (glMul 3 s6), glAdd s2 (glMul 3 s7),
   glAdd s3 (glMul 3 s8), s4⟩

/-- Primitive 5th root of unity `ζ = 3^((p - 1)/5) mod p` and its powers (matching `GoldilocksExt5`). -/
def ZETA1 : UInt64 := 1041288259238279555
def ZETA2 : UInt64 := 15820824984080659046
def ZETA3 : UInt64 := 211587555138949697
def ZETA4 : UInt64 := 1373043270956696022

@[inline] def frob1 (a : Ext5U64) : Ext5U64 :=
  ⟨a.c0, glMul a.c1 ZETA1, glMul a.c2 ZETA2, glMul a.c3 ZETA3, glMul a.c4 ZETA4⟩

@[inline] def frob2 (a : Ext5U64) : Ext5U64 :=
  ⟨a.c0, glMul a.c1 ZETA2, glMul a.c2 ZETA4, glMul a.c3 ZETA1, glMul a.c4 ZETA3⟩

@[inline] def frob3 (a : Ext5U64) : Ext5U64 :=
  ⟨a.c0, glMul a.c1 ZETA3, glMul a.c2 ZETA1, glMul a.c3 ZETA4, glMul a.c4 ZETA2⟩

@[inline] def frob4 (a : Ext5U64) : Ext5U64 :=
  ⟨a.c0, glMul a.c1 ZETA4, glMul a.c2 ZETA3, glMul a.c3 ZETA2, glMul a.c4 ZETA1⟩

/-- Exact inverse in `Fp^5` via Galois adjugate and branchless 73-mul `glInv`
(`0⁻¹ = 0`, zero `WellFounded.fix`, 100% `IxCC`-straight-line!). -/
def inv (a : Ext5U64) : Ext5U64 :=
  let adj := ((frob1 a).mul (frob2 a)).mul ((frob3 a).mul (frob4 a))
  let norm := (a.mul adj).c0
  if norm == 0 then zero
  else adj.scaleBase (glInv norm)

/-- Read `Ext5U64` at logical index `idx` from a flat `5 * N` `Array UInt64`. -/
@[inline] def getFlat (arr : Array UInt64) (idx : Nat) : Ext5U64 :=
  let off := 5 * idx
  ⟨arr.getD off 0, arr.getD (off + 1) 0, arr.getD (off + 2) 0,
   arr.getD (off + 3) 0, arr.getD (off + 4) 0⟩

/-- Write `Ext5U64` at logical index `idx` into a flat `5 * N` `Array UInt64`. -/
@[inline] def setFlat (arr : Array UInt64) (idx : Nat) (e : Ext5U64) : Array UInt64 :=
  let off := 5 * idx
  ((((arr.setIfInBounds off e.c0).setIfInBounds (off + 1) e.c1).setIfInBounds
    (off + 2) e.c2).setIfInBounds (off + 3) e.c3).setIfInBounds (off + 4) e.c4

/-- Pack an `Array GoldilocksExt5` into a flat `5 * N` `Array UInt64`. -/
def packExt5Array (xs : Array GoldilocksExt5) : Array UInt64 :=
  go xs xs.size 0 (Array.mkEmpty (5 * xs.size))
where
  go (xs : Array GoldilocksExt5) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, out => out
    | rem + 1, idx, out =>
      let e := xs.getD idx GoldilocksExt5.zero
      let out := ((((out.push e.c0.val).push e.c1.val).push e.c2.val).push e.c3.val).push e.c4.val
      go xs rem (idx + 1) out

/-- Unpack a flat `5 * N` `Array UInt64` into an `Array GoldilocksExt5`. -/
def unpackExt5Array (flat : Array UInt64) (n : Nat) : Array GoldilocksExt5 :=
  go flat n 0 (Array.mkEmpty n)
where
  go (flat : Array UInt64) : Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, idx, out =>
      go flat rem (idx + 1) (out.push (getFlat flat idx).toExt5)

end Ext5U64

/-- Evaluate a base-field polynomial `coeffs : Array UInt64` (lowest degree first)
at an `Fp^5` extension point `z : GoldilocksExt5` by Horner's rule. -/
def evalBasePolyAtExt5 (coeffs : Array UInt64) (z : GoldilocksExt5) : GoldilocksExt5 :=
  (go coeffs (Ext5U64.ofExt5 z) coeffs.size Ext5U64.zero).toExt5
where
  go (coeffs : Array UInt64) (z : Ext5U64) : Nat → Ext5U64 → Ext5U64
    | 0, acc => acc
    | i + 1, acc =>
      let prod := acc.mul z
      let ci := coeffs.getD i 0
      go coeffs z i { prod with c0 := glAdd prod.c0 ci }

/-- Evaluate an `Fp^5` polynomial `coeffs : Array GoldilocksExt5` at `z : GoldilocksExt5`. -/
def evalExt5Poly (coeffs : Array GoldilocksExt5) (z : GoldilocksExt5) : GoldilocksExt5 :=
  (go coeffs (Ext5U64.ofExt5 z) coeffs.size Ext5U64.zero).toExt5
where
  go (coeffs : Array GoldilocksExt5) (z : Ext5U64) : Nat → Ext5U64 → Ext5U64
    | 0, acc => acc
    | i + 1, acc =>
      let ci := Ext5U64.ofExt5 (coeffs.getD i GoldilocksExt5.zero)
      go coeffs z i ((acc.mul z).add ci)

/-- Pointwise addition of two `Fp^5` polynomials (padded to the larger length). -/
def ext5PolyAdd (a b : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  let n := max a.size b.size
  Array.ofFn (n := n) fun i =>
    (a.getD i.val GoldilocksExt5.zero).add (b.getD i.val GoldilocksExt5.zero)

/-- Pointwise subtraction of two `Fp^5` polynomials. -/
def ext5PolySub (a b : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  let n := max a.size b.size
  Array.ofFn (n := n) fun i =>
    (a.getD i.val GoldilocksExt5.zero).sub (b.getD i.val GoldilocksExt5.zero)

/-- Scale an `Fp^5` polynomial by an `Fp^5` scalar. -/
def ext5PolyScale (s : GoldilocksExt5) (a : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  a.map (s.mul ·)

/-- Schoolbook product of two `Fp^5` polynomials. -/
def ext5PolyMul (a b : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  if a.isEmpty || b.isEmpty then #[]
  else
    let outLen := a.size + b.size - 1
    outerLoop a b a.size 0 (Array.replicate outLen GoldilocksExt5.zero)
where
  innerLoop (b : Array GoldilocksExt5) (ai : GoldilocksExt5) (i : Nat) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, j, out =>
      let cur := out.getD (i + j) GoldilocksExt5.zero
      let prod := ai.mul (b.getD j GoldilocksExt5.zero)
      innerLoop b ai i rem (j + 1) (out.setIfInBounds (i + j) (cur.add prod))
  outerLoop (a b : Array GoldilocksExt5) : Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, i, out =>
      let ai := a.getD i GoldilocksExt5.zero
      outerLoop a b rem (i + 1) (innerLoop b ai i b.size 0 out)

/-- Montgomery batch inversion over `GoldilocksExt5`. -/
def ext5BatchInv (xs : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  let n := xs.size
  if n == 0 then #[]
  else
    let pre := buildPrefix xs n 0 GoldilocksExt5.one (Array.mkEmpty (n + 1))
    let total := pre.getD n GoldilocksExt5.zero
    if total == GoldilocksExt5.zero then
      xs.map fun e => (Ext5U64.ofExt5 e).inv.toExt5
    else
      let invAll := (Ext5U64.ofExt5 total).inv.toExt5
      let out := Array.replicate n GoldilocksExt5.zero
      backPass xs pre n invAll out
where
  buildPrefix (xs : Array GoldilocksExt5) :
      Nat → Nat → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, acc, pre => pre.push acc
    | rem + 1, idx, acc, pre =>
      buildPrefix xs rem (idx + 1) (acc.mul (xs.getD idx GoldilocksExt5.zero)) (pre.push acc)
  backPass (xs pre : Array GoldilocksExt5) :
      Nat → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | idx + 1, runningInv, out =>
      let res := runningInv.mul (pre.getD idx GoldilocksExt5.zero)
      let nextInv := runningInv.mul (xs.getD idx GoldilocksExt5.zero)
      backPass xs pre idx nextInv (out.setIfInBounds idx res)

/-! ## `Fp^5` Flat-Array Radix-2 DIF/DIT NTT & INTT (Base-Field Twiddles) -/

/-- Bit-reverse permutation on a flat `5 * 2^logN` `Array UInt64` of `Fp^5` elements. -/
def ext5BitRevPermuteFlat (flat : Array UInt64) (logN : Nat) : Array UInt64 :=
  let n := 1 <<< logN
  go logN n 0 flat
where
  go (logN : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, i, arr =>
      let j := reverseBitsLen i logN
      if i < j then
        let vi := Ext5U64.getFlat arr i
        let vj := Ext5U64.getFlat arr j
        let arr := Ext5U64.setFlat arr i vj
        let arr := Ext5U64.setFlat arr j vi
        go logN rem (i + 1) arr
      else
        go logN rem (i + 1) arr

/-- One DIT stage on a flat `5 * N` `Array UInt64` of `Fp^5` elements using
base-field twiddles `tw[0 .. half-1]` (5 scalar multiplies per butterfly). -/
def ext5DitStageFlat (flat tw : Array UInt64) (half numBlocks : Nat) : Array UInt64 :=
  let step := 2 * half
  blocksLoop tw half step numBlocks 0 flat
where
  innerLoop (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      let u := Ext5U64.getFlat arr (base + j)
      let v := Ext5U64.getFlat arr (base + j + half)
      let t := v.scaleBase (tw.getD j 0)
      let arr := Ext5U64.setFlat arr (base + j) (u.add t)
      let arr := Ext5U64.setFlat arr (base + j + half) (u.sub t)
      innerLoop tw base half rem (j + 1) arr
  blocksLoop (tw : Array UInt64) (half step : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, base, arr =>
      let arr' := innerLoop tw base half half 0 arr
      blocksLoop tw half step rem (base + step) arr'

/-- One DIF stage on a flat `5 * N` `Array UInt64` of `Fp^5` elements using
base-field twiddles `tw[0 .. half-1]`. -/
def ext5DifStageFlat (flat tw : Array UInt64) (half numBlocks : Nat) : Array UInt64 :=
  let step := 2 * half
  blocksLoop tw half step numBlocks 0 flat
where
  innerLoop (tw : Array UInt64) (base half : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, j, arr =>
      let u := Ext5U64.getFlat arr (base + j)
      let v := Ext5U64.getFlat arr (base + j + half)
      let w := tw.getD j 0
      let arr := Ext5U64.setFlat arr (base + j) (u.add v)
      let arr := Ext5U64.setFlat arr (base + j + half) ((u.sub v).scaleBase w)
      innerLoop tw base half rem (j + 1) arr
  blocksLoop (tw : Array UInt64) (half step : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, base, arr =>
      let arr' := innerLoop tw base half half 0 arr
      blocksLoop tw half step rem (base + step) arr'

/-- Core `Fp^5` DIT stages on a flat `5 * 2^logN` `Array UInt64`. -/
def ext5NttDitCoreFlat (flat : Array UInt64) (logN : Nat) (inv : Bool) : Array UInt64 :=
  stagesLoop logN inv logN 0 flat
where
  stagesLoop (logN : Nat) (inv : Bool) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, stage, arr =>
      let half := 1 <<< stage
      let numBlocks := 1 <<< (logN - 1 - stage)
      let root := if inv then twoAdicInvGen (stage + 1) else twoAdicGen (stage + 1)
      let tw := powersU64 root half
      stagesLoop logN inv rem (stage + 1) (ext5DitStageFlat arr tw half numBlocks)

/-- Core `Fp^5` DIF stages on a flat `5 * 2^logN` `Array UInt64`. -/
def ext5NttDifCoreFlat (flat : Array UInt64) (logN : Nat) (inv : Bool) : Array UInt64 :=
  stagesLoop logN inv logN flat
where
  stagesLoop (logN : Nat) (inv : Bool) : Nat → Array UInt64 → Array UInt64
    | 0, arr => arr
    | rem + 1, arr =>
      let stage := rem
      let half := 1 <<< stage
      let numBlocks := 1 <<< (logN - 1 - stage)
      let root := if inv then twoAdicInvGen (stage + 1) else twoAdicGen (stage + 1)
      let tw := powersU64 root half
      stagesLoop logN inv rem (ext5DifStageFlat arr tw half numBlocks)

/-- Forward `Fp^5` NTT (natural → natural order). -/
def ext5Ntt (xs : Array GoldilocksExt5) (logN : Nat) : Array GoldilocksExt5 :=
  let flat := Ext5U64.packExt5Array xs
  let out := ext5NttDitCoreFlat (ext5BitRevPermuteFlat flat logN) logN false
  Ext5U64.unpackExt5Array out (1 <<< logN)

/-- Forward `Fp^5` DIF NTT (natural → bit-reversed order, zero bit-rev). -/
def ext5NttDifBitRev (xs : Array GoldilocksExt5) (logN : Nat) : Array GoldilocksExt5 :=
  let flat := Ext5U64.packExt5Array xs
  let out := ext5NttDifCoreFlat flat logN false
  Ext5U64.unpackExt5Array out (1 <<< logN)

/-- Inverse `Fp^5` NTT (natural evaluations → natural coefficients). -/
def ext5Intt (xs : Array GoldilocksExt5) (logN : Nat) : Array GoldilocksExt5 :=
  let n := 1 <<< logN
  let nInv := glInv n.toUInt64
  let flat := Ext5U64.packExt5Array xs
  let out := scaleInPlace (ext5BitRevPermuteFlat (ext5NttDifCoreFlat flat logN true) logN) nInv
  Ext5U64.unpackExt5Array out n

/-- Inverse `Fp^5` DIT NTT (bit-reversed evaluations → natural coefficients,
zero bit-reversal). Recovers `finalPoly` directly from the final folded FRI
evaluation vector on `domainPoint n arities.sum k`. -/
def ext5InttBitRev (xs : Array GoldilocksExt5) (logN : Nat) : Array GoldilocksExt5 :=
  let n := 1 <<< logN
  let nInv := glInv n.toUInt64
  let flat := Ext5U64.packExt5Array xs
  let out := scaleInPlace (ext5NttDitCoreFlat flat logN true) nInv
  Ext5U64.unpackExt5Array out n

/-- Inverse `Fp^5` coset interpolation from natural-order evaluations on
`shift · ⟨ω_{logN}⟩` → natural-order coefficients. -/
def ext5CosetIntt (evals : Array GoldilocksExt5) (logN : Nat)
    (shift : UInt64 := COSET_SHIFT) : Array GoldilocksExt5 :=
  let coeffsShifted := ext5Intt evals logN
  let shiftInv := glInv shift
  let n := 1 <<< logN
  go coeffsShifted shiftInv n 0 1 (Array.mkEmpty n)
where
  go (cs : Array GoldilocksExt5) (shiftInv : UInt64) :
      Nat → Nat → UInt64 → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, _, out => out
    | rem + 1, i, sInvPow, out =>
      let e := (Ext5U64.ofExt5 (cs.getD i GoldilocksExt5.zero)).scaleBase sInvPow
      go cs shiftInv rem (i + 1) (glMul sInvPow shiftInv) (out.push e.toExt5)

/-! ## Algebraic Sanity Checks (`#guard`, Fast & Zero-`WellFounded.fix`) -/

#guard nttInttRoundtripCheck #[7, 42] 1
#guard nttInttRoundtripCheck #[1, 2, 3, 4] 2
#guard nttInPlace #[1, 2, 3, 4] 2 == dftSpec #[1, 2, 3, 4] 2
#guard nttLinearityCheck #[3, 1, 4, 1] #[5, 9, 2, 6] 11 13 2
#guard cosetLdeParityCheck #[10, 20, 30, 40] 2 2
#guard glMul 7 (glInv 7) == 1 && glInv 0 == 0 && glInv 1 == 1
#guard
  let e : GoldilocksExt5 := ⟨Goldilocks.ofNat 3, Goldilocks.ofNat 5, Goldilocks.ofNat 7,
    Goldilocks.ofNat 11, Goldilocks.ofNat 13⟩
  (Ext5U64.ofExt5 e).inv.toExt5 == e.inv && (Ext5U64.zero.inv == Ext5U64.zero)

end Cryptix.Ntt.Goldilocks
