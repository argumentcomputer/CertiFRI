import Cryptix.CertiWHIR.Ext5Air
import Cryptix.CertiFRI.P3.Blake2b
import Cryptix.CertiFRI.P3.V7Transcript

/-!
# `Blake2b512Chip` `4`-Row LSB-Banked `20`-Column Executable AIR Specification

Pure Mathlib-free executable AIR specification matching `whir-d2-interface-spec.md` §1 & §2.2
byte-for-byte:

* **26 contiguous half-rounds per compression (`104` macro-rows = `416` base rows):**
  - `h_local = 0` (`h_0 = 0`, even): `B2Init` (`s_B = 1, is_fin = 0`)
  - `h_local = 1, 3, ..., 23` (`h_0 = 1`, odd): Rounds `0..11` Column step (`s_G = 1`)
  - `h_local = 2, 4, ..., 24` (`h_0 = 0`, even): Rounds `0..11` Diagonal step (`s_G = 1`)
  - `h_local = 25` (`h_0 = 1`, odd): `B2Fin` (`s_B = 1, is_fin = 1`)
* **Algebraic half-round & lane indexing (`h(g) = ∑_{j=0}^{m-5} 2^j x_{4+j}`, `lane = x_2 + 2*x_3`):**
  `W_shift` is `40` `Ext5` values (`AIR_SHIFT_EVALS = 40`, Helium QC P0-1 `#1303`):
  `a_in[0..7], c_in[0..7], b_in[0..7], d_in[0..7]` plus predecessor selector bits
  `s_g_prev[0..4]` and `s_b_init_prev[0..4]` at `(π_a, π_b, π_c, π_d)` enforcing an unbroken
  26-step `B2Init -> 24×G -> B2Fin` chain with zero bypass.
* **Algebraic `ByteXorLut(2^16)` + `Carry4Lut(81)` (ZERO preprocessed trees):**
  `u_j(g), v_j(g), w_j(g)` computed directly from `(x_2..x_{13})`; `Carry4Lut` encoded as
  sums of 8 Boolean bits `c_k = b_{k,0} + b_{k,1} ∈ {0, 1, 2}` (strict degree `≤ 3`).
* **Strict `rotr63` `split7` + derived degree-1 carries (`c_lo, c_hi`) + `16`-leaf packing.**
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Blake2b512Air

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Ext5Air

/-! ## 1. Field Constants & RFC 7693 `IV` Byte Table -/

/-- `(2)^{-1} mod p = (p + 1) / 2 = 0x7FFF_FFFF_8000_0001 = 9223372034707292161`. -/
def inv2Base : Goldilocks := Goldilocks.ofNat 0x7FFFFFFF80000001

/-- `(256)^{-1} mod p = 0xFEFF_FFFF_0100_0001 = 18374686475393433601`. -/
def inv256Base : Goldilocks := Goldilocks.ofNat 0xFEFFFFFF01000001

/-- `(2^32)^{-1} mod p = 0xFFFF_FFFE_0000_0002 = 18446744065119617026`. -/
def inv2_32Base : Goldilocks := Goldilocks.ofNat 0xFFFFFFFE00000002

/-- `(2)^{-1}` embedded in `GoldilocksExt5`. -/
def inv2Ext5 : GoldilocksExt5 := GoldilocksExt5.embed inv2Base

/-- `(256)^{-1}` embedded in `GoldilocksExt5`. -/
def inv256Ext5 : GoldilocksExt5 := GoldilocksExt5.embed inv256Base

/-- `(2^32)^{-1}` embedded in `GoldilocksExt5`. -/
def inv2_32Ext5 : GoldilocksExt5 := GoldilocksExt5.embed inv2_32Base

/-- Number of frozen `BLAKE2b-512` 16-byte `personal` domains in `DomH0Lut(32)` (`0..25`). -/
def numBlake2bDomains : Nat := 26

/-- Map `DomH0Lut` domain ID (`0..25`, matching `gadgets.rs::DOM_*`) to `Blake2bDomain`. -/
def blake2bDomainOfId : Nat → Blake2bDomain
  | 0  => .whirTranscriptInit
  | 1  => .whirAbsorb
  | 2  => .whirSqueeze
  | 3  => .whirLeaf
  | 4  => .whirZkLeaf
  | 5  => .whirNode
  | 6  => .whirPow
  | 7  => .whirOod
  | 8  => .whirSumcheck
  | 9  => .whirShift
  | 10 => .v7MerkleLeaf
  | 11 => .v7MerkleCompress
  | 12 => .v7TranscriptAbsorbSingle
  | 13 => .v7TranscriptSqueezeSingle
  | 14 => .v7TranscriptAbsorbBatch
  | 15 => .v7TranscriptSqueezeBatch
  | 16 => .v7VerifyingKey
  | 17 => .v7ZkMerkleLeaf
  | 18 => .v7ZkMerkleCompress
  | 19 => .v7ZkTranscriptAbsorbSingle
  | 20 => .v7ZkTranscriptSqueezeSingle
  | 21 => .v7ZkTranscriptAbsorbBatch
  | 22 => .v7ZkTranscriptSqueezeBatch
  | 23 => .v7ZkVerifyingKey
  | 24 => .v7VkAuth
  | 25 => .v7Claim
  | _  => .whirTranscriptInit

/-- Exact RFC 7693 `BLAKE2b-512` initial chaining state `H0` (`8` `UInt64` words) for `domId`. -/
def blake2bDomainH0 (domId : Nat) : Digest64 :=
  (blake2bDomainOfId domId).initState

/-- Domain ID `25` (`DOM_V7_CLAIM`) maps to `Blake2bDomain.v7Claim`. -/
theorem blake2bDomainOfId_v7Claim : blake2bDomainOfId 25 = .v7Claim := rfl

/-- All `26` `DomH0Lut(32)` active domain IDs (`0..25`) map to pairwise-distinct `Blake2bDomain`s. -/
theorem blake2bDomainOfId_table_nodup :
    ((List.range numBlake2bDomains).map blake2bDomainOfId).Nodup := by
  decide

/-- RFC 7693 `BLAKE2b-512` base parameter word `IV[0] ^ 0x0101_0040`. -/
def blake2bH0BaseW0 : UInt64 := iv.w0 ^^^ 0x01010040

/-- Fixed first 6 words of `H0` shared by ALL personalized `BLAKE2b-512` domains (`k ∈ Fin 6`). -/
def blake2bFixedH0Word (k : Fin 6) : UInt64 :=
  match k.val with
  | 0 => blake2bH0BaseW0
  | 1 => iv.w1
  | 2 => iv.w2
  | 3 => iv.w3
  | 4 => iv.w4
  | _ => iv.w5

/-- RFC 7693 `IV` word `i ∈ Fin 8`. -/
def ivWord (i : Fin 8) : UInt64 :=
  match i.val with
  | 0 => iv.w0
  | 1 => iv.w1
  | 2 => iv.w2
  | 3 => iv.w3
  | 4 => iv.w4
  | 5 => iv.w5
  | 6 => iv.w6
  | _ => iv.w7

/-- Byte `j ∈ Fin 8` (little-endian) of RFC 7693 `IV[w]` (`< 256`). -/
def ivByteNat (w j : Fin 8) : Nat :=
  ((ivWord w >>> (8 * j.val).toUInt64) &&& 0xFF).toNat

/-- RFC 7693 `IV[w]` byte `j` as a `Goldilocks` element. -/
def ivByteBase (w j : Fin 8) : Goldilocks :=
  Goldilocks.ofNat (ivByteNat w j)

/-- RFC 7693 `IV[w]` byte `j` as a `GoldilocksExt5` element. -/
def ivByteExt5 (w j : Fin 8) : GoldilocksExt5 :=
  GoldilocksExt5.embed (ivByteBase w j)

/-- RFC 7693 `SIGMA` word index `σ(r, idx)` for round `r` and position `idx : Fin 16`. -/
def sigmaIdx (r : Nat) (idx : Fin 16) : Fin 16 :=
  match r % 10 with
  | 0 => idx
  | 1 => #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3][idx.val]!
  | 2 => #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4][idx.val]!
  | 3 => #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8][idx.val]!
  | 4 => #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13][idx.val]!
  | 5 => #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9][idx.val]!
  | 6 => #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11][idx.val]!
  | 7 => #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10][idx.val]!
  | 8 => #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5][idx.val]!
  | _ => #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0][idx.val]!

/-! ## 2. Algebraic Hypercube Coordinates & Routing Bijections `(π_a, π_b, π_c, π_d)` (§1.3) -/

/-- Shifted predecessor state bytes (`32` elements: `a_in, c_in, b_in, d_in`) plus P0-1
predecessor selector bits (`8` elements: `s_g_prev[0..4], s_b_init_prev[0..4]` in exact
`[pa, pb, pc, pd]` order, `AIR_SHIFT_EVALS = 40`, Helium QC `#1302`/`#1303`). -/
structure ShiftIn (EF : Type) where
  aIn        : Fin 8 → EF
  cIn        : Fin 8 → EF
  bIn        : Fin 8 → EF
  dIn        : Fin 8 → EF
  sGPrev     : Fin 4 → EF
  sBInitPrev : Fin 4 → EF

/-- Decode `ShiftIn` from a `40`-element array
(`aIn[0..7], cIn[0..7], bIn[0..7], dIn[0..7], sGPrev[0..3], sBInitPrev[0..3]`). -/
def shiftInOfArray {EF : Type} [Inhabited EF] (arr : Array EF) : Option (ShiftIn EF) :=
  if arr.size == 40 then
    some {
      aIn := fun j => arr[j.val]!
      cIn := fun j => arr[8 + j.val]!
      bIn := fun j => arr[16 + j.val]!
      dIn := fun j => arr[24 + j.val]!
      sGPrev := fun r => arr[32 + r.val]!
      sBInitPrev := fun r => arr[36 + r.val]!
    }
  else
    none

/-- Embed a base-field `ShiftIn Goldilocks` into `ShiftIn GoldilocksExt5`. -/
def embedShiftIn (s : ShiftIn Goldilocks) : ShiftIn GoldilocksExt5 where
  aIn j := GoldilocksExt5.embed (s.aIn j)
  cIn j := GoldilocksExt5.embed (s.cIn j)
  bIn j := GoldilocksExt5.embed (s.bIn j)
  dIn j := GoldilocksExt5.embed (s.dIn j)
  sGPrev r := GoldilocksExt5.embed (s.sGPrev r)
  sBInitPrev r := GoldilocksExt5.embed (s.sBInitPrev r)

/-- Predecessor macro-row `(h_prev, L_prev)` for `π_a(h, L) = (h - 1, L)`. -/
@[inline] def piA (h L : Nat) : Nat × Nat := (h - 1, L)
/-- Predecessor macro-row `(h_prev, L_prev)` for `π_c(h, L) = (h - 1, L ^ 2)`. -/
@[inline] def piC (h L : Nat) : Nat × Nat := (h - 1, L ^^^ 2)
/-- Predecessor macro-row `(h_prev, L_prev)` for
`π_b(h, L) = (h - 1, if h % 2 = 0 then (L + 1) % 4 else (L + 3) % 4)`. -/
@[inline] def piB (h L : Nat) : Nat × Nat :=
  (h - 1, if h % 2 == 0 then (L + 1) % 4 else (L + 3) % 4)
/-- Predecessor macro-row `(h_prev, L_prev)` for
`π_d(h, L) = (h - 1, if h % 2 = 0 then (L + 3) % 4 else (L + 1) % 4)`. -/
@[inline] def piD (h L : Nat) : Nat × Nat :=
  (h - 1, if h % 2 == 0 then (L + 3) % 4 else (L + 1) % 4)

/-- Pack `(h, L)` (`L < 4`) into macro-row index `g = 4 * h + L`. -/
@[inline] def macroIdx (h L : Nat) : Nat := 4 * h + L

/-- Read the `ShiftIn` predecessor values (32 byte-state + 8 P0-1 selector shifts in exact
`[pa, pb, pc, pd]` order) at `(h, L)` (`h ≥ 1`) from a macro-row trace.
At `h = 0`, returns all zeros (matching `eq_π_*(0, y) = 0`, blocking `h = 0` wrap-around). -/
def shiftInAt {EF : Type} [FieldOps EF] (trace : Nat → MacroRow EF) (h L : Nat) : ShiftIn EF :=
  if h == 0 then
    { aIn := fun _ => 0, cIn := fun _ => 0, bIn := fun _ => 0, dIn := fun _ => 0,
      sGPrev := fun _ => 0, sBInitPrev := fun _ => 0 }
  else
    let (ha, la) := piA h L
    let (hc, lc) := piC h L
    let (hb, lb) := piB h L
    let (hd, ld) := piD h L
    let predIdx : Fin 4 → Nat
      | ⟨0, _⟩ => macroIdx ha la
      | ⟨1, _⟩ => macroIdx hb lb
      | ⟨2, _⟩ => macroIdx hc lc
      | ⟨_, _⟩ => macroIdx hd ld
    { aIn := fun j => trace (macroIdx ha la) 2 ⟨j.val, by omega⟩
      cIn := fun j => trace (macroIdx hc lc) 2 ⟨8 + j.val, by omega⟩
      bIn := fun j => trace (macroIdx hb lb) 3 ⟨j.val, by omega⟩
      dIn := fun j => trace (macroIdx hd ld) 3 ⟨8 + j.val, by omega⟩
      sGPrev := fun r => selG (trace (predIdx r))
      sBInitPrev := fun r => selBInit (trace (predIdx r)) }

/-- Single-bit odd-characteristic equality polynomial `(1 - a)(1 - b) + a * b`. -/
@[inline] def eqBit (a b : GoldilocksExt5) : GoldilocksExt5 :=
  ((GoldilocksExt5.one.sub a).mul (GoldilocksExt5.one.sub b)).add (a.mul b)

/-- Multilinear successor kernel `eq_succ(y, z)`:
`∑_{j=0}^{k-1} (1 - y_j) * z_j * (∏_{i < j} y_i * (1 - z_i)) * (∏_{i > j} eq(y_i, z_i))`.
Evaluates to `1` on Boolean `(y, z)` iff `int(z) = int(y) + 1` (and `0` at `z = 0`). -/
def eqSucc (y z : Array GoldilocksExt5) : GoldilocksExt5 :=
  let k := min y.size z.size
  Id.run do
    let mut acc := GoldilocksExt5.zero
    let mut pref := GoldilocksExt5.one
    for j in [0:k] do
      let yj := y[j]!
      let zj := z[j]!
      let mut suf := GoldilocksExt5.one
      for i in [j + 1:k] do
        suf := suf.mul (eqBit y[i]! z[i]!)
      let term := (pref.mul ((GoldilocksExt5.one.sub yj).mul zj)).mul suf
      acc := acc.add term
      pref := pref.mul (yj.mul (GoldilocksExt5.one.sub zj))
    return acc

/-- 2-bit lane equality polynomial `eq((x_2, x_3), L)` for `L ∈ Fin 4`. -/
@[inline] def eqLane {EF : Type} [FieldOps EF] (L : Fin 4) (x2 x3 : EF) : EF :=
  let f0 := if L.val % 2 == 1 then x2 else (1 : EF) - x2
  let f1 := if L.val / 2 == 1 then x3 else (1 : EF) - x3
  f0 * f1

/-- Multilinear rotation kernel `rot_p1(z_l, y_l) = ∑_{L=0}^3 eq(z_l, L) * eq(y_l, (L + 1) & 3)`. -/
def rotP1 (z0 z1 y0 y1 : GoldilocksExt5) : GoldilocksExt5 :=
  let t0 := (eqLane ⟨0, by decide⟩ z0 z1).mul (eqLane ⟨1, by decide⟩ y0 y1)
  let t1 := (eqLane ⟨1, by decide⟩ z0 z1).mul (eqLane ⟨2, by decide⟩ y0 y1)
  let t2 := (eqLane ⟨2, by decide⟩ z0 z1).mul (eqLane ⟨3, by decide⟩ y0 y1)
  let t3 := (eqLane ⟨3, by decide⟩ z0 z1).mul (eqLane ⟨0, by decide⟩ y0 y1)
  ((t0.add t1).add t2).add t3

/-- Multilinear rotation kernel `rot_m1(z_l, y_l) = ∑_{L=0}^3 eq(z_l, L) * eq(y_l, (L + 3) & 3)`. -/
def rotM1 (z0 z1 y0 y1 : GoldilocksExt5) : GoldilocksExt5 :=
  let t0 := (eqLane ⟨0, by decide⟩ z0 z1).mul (eqLane ⟨3, by decide⟩ y0 y1)
  let t1 := (eqLane ⟨1, by decide⟩ z0 z1).mul (eqLane ⟨0, by decide⟩ y0 y1)
  let t2 := (eqLane ⟨2, by decide⟩ z0 z1).mul (eqLane ⟨1, by decide⟩ y0 y1)
  let t3 := (eqLane ⟨3, by decide⟩ z0 z1).mul (eqLane ⟨2, by decide⟩ y0 y1)
  ((t0.add t1).add t2).add t3

/-- Multilinear extension kernel `eq_π_a(z_hi, y_hi) = eq(z_l, y_l) * eq_succ(y_h, z_h)`. -/
def eqPiA (zHi yHi : Array GoldilocksExt5) : GoldilocksExt5 :=
  if zHi.size < 3 || yHi.size != zHi.size then
    GoldilocksExt5.zero
  else
    let eL := (eqBit zHi[0]! yHi[0]!).mul (eqBit zHi[1]! yHi[1]!)
    eL.mul (eqSucc (yHi.extract 2 yHi.size) (zHi.extract 2 zHi.size))

/-- Multilinear extension kernel `eq_π_c(z_hi, y_hi) = eq(z_l0, y_l0) * eq(1 - z_l1, y_l1) * eq_succ(y_h, z_h)`. -/
def eqPiC (zHi yHi : Array GoldilocksExt5) : GoldilocksExt5 :=
  if zHi.size < 3 || yHi.size != zHi.size then
    GoldilocksExt5.zero
  else
    let eL := (eqBit zHi[0]! yHi[0]!).mul (eqBit (GoldilocksExt5.one.sub zHi[1]!) yHi[1]!)
    eL.mul (eqSucc (yHi.extract 2 yHi.size) (zHi.extract 2 zHi.size))

/-- Multilinear extension kernel `eq_π_b(z_hi, y_hi)` (`whir-d2-interface-spec.md` §1.3). -/
def eqPiB (zHi yHi : Array GoldilocksExt5) : GoldilocksExt5 :=
  if zHi.size < 3 || yHi.size != zHi.size then
    GoldilocksExt5.zero
  else
    let z0 := zHi[0]!; let z1 := zHi[1]!; let zh0 := zHi[2]!
    let y0 := yHi[0]!; let y1 := yHi[1]!; let yh0 := yHi[2]!
    let zRest := zHi.extract 3 zHi.size
    let yRest := yHi.extract 3 yHi.size
    let evenTerm := (((GoldilocksExt5.one.sub zh0).mul yh0).mul (eqSucc yRest zRest)).mul
      (rotP1 z0 z1 y0 y1)
    let eqRest := (eqEval zRest yRest).getD GoldilocksExt5.zero
    let oddTerm := ((zh0.mul (GoldilocksExt5.one.sub yh0)).mul eqRest).mul
      (rotM1 z0 z1 y0 y1)
    evenTerm.add oddTerm

/-- Multilinear extension kernel `eq_π_d(z_hi, y_hi)` (`whir-d2-interface-spec.md` §1.3). -/
def eqPiD (zHi yHi : Array GoldilocksExt5) : GoldilocksExt5 :=
  if zHi.size < 3 || yHi.size != zHi.size then
    GoldilocksExt5.zero
  else
    let z0 := zHi[0]!; let z1 := zHi[1]!; let zh0 := zHi[2]!
    let y0 := yHi[0]!; let y1 := yHi[1]!; let yh0 := yHi[2]!
    let zRest := zHi.extract 3 zHi.size
    let yRest := yHi.extract 3 yHi.size
    let evenTerm := (((GoldilocksExt5.one.sub zh0).mul yh0).mul (eqSucc yRest zRest)).mul
      (rotM1 z0 z1 y0 y1)
    let eqRest := (eqEval zRest yRest).getD GoldilocksExt5.zero
    let oddTerm := ((zh0.mul (GoldilocksExt5.one.sub yh0)).mul eqRest).mul
      (rotP1 z0 z1 y0 y1)
    evenTerm.add oddTerm

/-- Algebraic lane coordinate `lane(x_hi) = x_2 + 2 * x_3` (`x_2 = xHi[0], x_3 = xHi[1]`). -/
@[inline] def laneOfBits {EF : Type} [FieldOps EF] (xHi : Array EF) : EF :=
  let x2 := xHi.getD 0 0
  let x3 := xHi.getD 1 0
  x2 + ((1 : EF) + (1 : EF)) * x3

/-- Algebraic rotated lane `(lane + 1) & 3 = (1 - x_2) + 2 * (x_3 + x_2 - 2 * x_2 * x_3)`. -/
@[inline] def laneRotP1OfBits {EF : Type} [FieldOps EF] (xHi : Array EF) : EF :=
  let x2 := xHi.getD 0 0
  let x3 := xHi.getD 1 0
  let two : EF := (1 : EF) + (1 : EF)
  ((1 : EF) - x2) + two * (x3 + x2 - two * x2 * x3)

/-- Algebraic half-round index `h(g) = ∑_{j=0}^{m-5} 2^j * x_{4+j}` (`x_{4+j} = xHi[2+j]`). -/
def halfRoundOfBits {EF : Type} [FieldOps EF] (xHi : Array EF) : EF :=
  let two : EF := (1 : EF) + (1 : EF)
  let rec go (idx : Nat) (acc pow2 : EF) : Nat → EF
    | 0 => acc
    | rem + 1 => go (idx + 1) (acc + pow2 * xHi.getD idx 0) (pow2 * two) rem
  go 2 0 1 (xHi.size - 2)

/-- Half-round parity bit `h_0 = x_4 = xHi[2]`. -/
@[inline] def h0OfBits {EF : Type} [FieldOps EF] (xHi : Array EF) : EF :=
  xHi.getD 2 0

/-! ## 3. `G`-Call Slot Map, Derived Degree-1 Carries, and Degree `≤ 3` Constraints (§1.4–§1.5) -/

section GCall

variable {EF : Type} [FieldOps EF]

@[inline] def gA1 (w : MacroRow EF) (j : Fin 8) : EF := w 0 ⟨j.val, by omega⟩
@[inline] def gD1 (w : MacroRow EF) (j : Fin 8) : EF := w 0 ⟨8 + j.val, by omega⟩
@[inline] def gXLo (w : MacroRow EF) : EF := w 0 16
@[inline] def gXHi (w : MacroRow EF) : EF := w 0 17
@[inline] def gYLo (w : MacroRow EF) : EF := w 0 18
@[inline] def gYHi (w : MacroRow EF) : EF := w 0 19
@[inline] def gC1 (w : MacroRow EF) (j : Fin 8) : EF := w 1 ⟨j.val, by omega⟩
@[inline] def gB1 (w : MacroRow EF) (j : Fin 8) : EF := w 1 ⟨8 + j.val, by omega⟩
@[inline] def gA2 (w : MacroRow EF) (j : Fin 8) : EF := w 2 ⟨j.val, by omega⟩
@[inline] def gC2 (w : MacroRow EF) (j : Fin 8) : EF := w 2 ⟨8 + j.val, by omega⟩
@[inline] def gB2 (w : MacroRow EF) (j : Fin 8) : EF := w 3 ⟨j.val, by omega⟩
@[inline] def gD2 (w : MacroRow EF) (j : Fin 8) : EF := w 3 ⟨8 + j.val, by omega⟩

/-- `rotr63` `split7` bits `t[0..7]` (`Bank 1 Cols 16..19` and `Bank 2 Cols 16..19`). -/
@[inline] def gSplitT (w : MacroRow EF) (j : Fin 8) : EF :=
  if h : j.val < 4 then
    w 1 ⟨16 + j.val, by omega⟩
  else
    w 2 ⟨12 + j.val, by omega⟩

/-- Little-endian low 32-bit limb `u[0] + 256*u[1] + 65536*u[2] + 16777216*u[3]`. -/
@[inline] def lo32 (u : Fin 8 → EF) : EF :=
  let c256 : EF := fieldOfNat 256
  let c65536 : EF := fieldOfNat 65536
  let c16777216 : EF := fieldOfNat 16777216
  u 0 + c256 * u 1 + c65536 * u 2 + c16777216 * u 3

/-- Little-endian high 32-bit limb `u[4] + 256*u[5] + 65536*u[6] + 16777216*u[7]`. -/
@[inline] def hi32 (u : Fin 8 → EF) : EF :=
  let c256 : EF := fieldOfNat 256
  let c65536 : EF := fieldOfNat 65536
  let c16777216 : EF := fieldOfNat 16777216
  u 4 + c256 * u 5 + c65536 * u 6 + c16777216 * u 7

/-- The 8 derived degree-1 carries `(cLo1, cHi1, cLo2, cHi2, cLo3, cHi3, cLo4, cHi4)` of one
`BLAKE2b` `G`-call (`whir-d2-interface-spec.md` §1.5). -/
structure GCarries (EF : Type) where
  cLo1 : EF
  cHi1 : EF
  cLo2 : EF
  cHi2 : EF
  cLo3 : EF
  cHi3 : EF
  cLo4 : EF
  cHi4 : EF

/-- Compute the 8 derived degree-1 carries from `(w, sIn, inv2_32)` (ZERO witness columns). -/
def computeGCarries (inv2_32 : EF) (w : MacroRow EF) (sIn : ShiftIn EF) : GCarries EF :=
  let cLo1 := (lo32 sIn.aIn + lo32 sIn.bIn + gXLo w - lo32 (gA1 w)) * inv2_32
  let cHi1 := (hi32 sIn.aIn + hi32 sIn.bIn + gXHi w + cLo1 - hi32 (gA1 w)) * inv2_32
  let cLo2 := (lo32 sIn.cIn + lo32 (gD1 w) - lo32 (gC1 w)) * inv2_32
  let cHi2 := (hi32 sIn.cIn + hi32 (gD1 w) + cLo2 - hi32 (gC1 w)) * inv2_32
  let cLo3 := (lo32 (gA1 w) + lo32 (gB1 w) + gYLo w - lo32 (gA2 w)) * inv2_32
  let cHi3 := (hi32 (gA1 w) + hi32 (gB1 w) + gYHi w + cLo3 - hi32 (gA2 w)) * inv2_32
  let cLo4 := (lo32 (gC1 w) + lo32 (gD2 w) - lo32 (gC2 w)) * inv2_32
  let cHi4 := (hi32 (gC1 w) + hi32 (gD2 w) + cLo4 - hi32 (gC2 w)) * inv2_32
  ⟨cLo1, cHi1, cLo2, cHi2, cLo3, cHi3, cLo4, cHi4⟩

/-- Exact `G`-call algebraic constraint residuals (16 polynomials, ALL strict degree `≤ 3`):
1. 4 binary `add2` carries `s_G * c * (c - 1) = 0` (degree 3)
2. 8 Boolean `rotr63` `split7` bits `s_G * t[i] * (t[i] - 1) = 0` (degree 3)
3. 4 P0-1 predecessor-row-type constraints `s_G * (1 - s_g_prev[r] - s_b_init_prev[r]) = 0`
   (`r ∈ 0..3` in `[pa, pb, pc, pd]` order, degree 2, Helium QC `#1302`/`#1303`). -/
def gCallResiduals (inv2_32 : EF) (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  let sG := selG w
  let cs := computeGCarries inv2_32 w sIn
  let add2Carries :=
    [ sG * cs.cLo2 * (cs.cLo2 - 1),
      sG * cs.cHi2 * (cs.cHi2 - 1),
      sG * cs.cLo4 * (cs.cLo4 - 1),
      sG * cs.cHi4 * (cs.cHi4 - 1) ]
  let splitBits := (List.finRange 8).map fun i =>
    let ti := gSplitT w i
    sG * ti * (ti - 1)
  let predType := (List.finRange 4).map fun r =>
    sG * ((1 : EF) - sIn.sGPrev r - sIn.sBInitPrev r)
  predType ++ add2Carries ++ splitBits

/-- P0-1 `B2Fin` predecessor-row-type constraints (`4` polynomials, degree 2, Helium QC `#1302`/`#1303`):
every `s_B_fin` predecessor `(pa, pb, pc, pd)` MUST be `s_G` (`s_B_fin * (1 - s_g_prev[r]) = 0`). -/
def b2FinPredResiduals (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  let sBF := selBFin w
  (List.finRange 4).map fun r => sBF * ((1 : EF) - sIn.sGPrev r)

end GCall

/-- The 34 bus interactions of a `G`-call row (`s_G = 1`, multiplicity `+1` inside the `s_G`-gated
leaves): 32 `TAG_XOR` lookups (steps 1..4) + 1 `TAG_CARRY4` + 1 `TAG_MSG_PAIR`. -/
def gCallInteractions (betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    Array (BusInteraction GoldilocksExt5) :=
  let c128 : GoldilocksExt5 := ext5OfNat 128
  let cs := computeGCarries inv2_32Ext5 w sIn
  let step1 := (Array.ofFn (n := 8) fun j =>
    let jRot : Fin 8 := ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sIn.dIn j, gA1 w j, gD1 w jRot]⟩)
  let step2 := (Array.ofFn (n := 8) fun j =>
    let jRot : Fin 8 := ⟨(j.val + 5) % 8, Nat.mod_lt _ (by decide)⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sIn.bIn j, gC1 w j, gB1 w jRot]⟩)
  let step3 := (Array.ofFn (n := 8) fun j =>
    let jRot : Fin 8 := ⟨(j.val + 6) % 8, Nat.mod_lt _ (by decide)⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [gD1 w j, gA2 w j, gD2 w jRot]⟩)
  let step4 := (Array.ofFn (n := 8) fun j =>
    let jPrev : Fin 8 := ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
    let wj := ((gB2 w j).sub (gSplitT w jPrev)).mul inv2Ext5 |>.add (c128.mul (gSplitT w j))
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [gB1 w j, gC2 w j, wj]⟩)
  let carry4 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagCarry4 [cs.cLo1, cs.cHi1, cs.cLo3, cs.cHi3]⟩
  let msgPair : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagMsgPair
      [halfRoundOfBits xHi, laneOfBits xHi, gXLo w, gXHi w, gYLo w, gYHi w]⟩
  step1 ++ step2 ++ step3 ++ step4 ++ #[carry4, msgPair]

/-- Pack the 34 `G`-call interactions into the 16 `s_G` leaves (`whir-d2-interface-spec.md` §2.2):
`j = 0..12` pairs (`26` `TAG_XOR`), `j = 13..14` triples (`6` `TAG_XOR`), `j = 15` pair
(`TAG_CARRY4` + `TAG_MSG_PAIR`). Each leaf has `deg_W(N) ≤ 3, deg_W(D) ≤ 3`. -/
def gCallLeaves (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    Array (GoldilocksExt5 × GoldilocksExt5) :=
  let xs := gCallInteractions betaBus xHi w sIn
  let pairs := Array.ofFn (n := 13) fun j =>
    leafOfTwo alphaLu xs[2 * j.val]! xs[2 * j.val + 1]!
  let l13 := leafOfThree alphaLu xs[26]! xs[27]! xs[28]!
  let l14 := leafOfThree alphaLu xs[29]! xs[30]! xs[31]!
  let l15 := leafOfTwo alphaLu xs[32]! xs[33]!
  pairs ++ #[l13, l14, l15]

/-! ## 4. `B2Init` / `B2Fin` Boundary Macro-Row Constraints & Leaves (§1.6) -/

section B2Boundary

variable {EF : Type} [FieldOps EF]

/-- `B2Init` byte counter `t_lo[0..3]` (`Bank 0, Cols 0..3`, padded with `0` for `4..7`). -/
@[inline] def b2InitTLoByte (w : MacroRow EF) (j : Fin 4) : EF := w 0 ⟨j.val, by omega⟩

/-- `B2Init` 32-bit byte counter `lo32(t_lo)`. -/
@[inline] def b2InitTLo32 (w : MacroRow EF) : EF :=
  let c256 : EF := fieldOfNat 256
  let c65536 : EF := fieldOfNat 65536
  let c16777216 : EF := fieldOfNat 16777216
  w 0 0 + c256 * w 0 1 + c65536 * w 0 2 + c16777216 * w 0 3

/-- `B2Init` final-block flag `f0 ∈ {0, 1}` (`Bank 0, Col 4`). -/
@[inline] def b2InitF0 (w : MacroRow EF) : EF := w 0 4

/-- `B2Fin` slot accessors (`whir-d2-interface-spec.md` §1.6). -/
@[inline] def b2FinT0 (w : MacroRow EF) (j : Fin 8) : EF := w 0 ⟨j.val, by omega⟩
@[inline] def b2FinHInLo (w : MacroRow EF) (j : Fin 8) : EF := w 0 ⟨8 + j.val, by omega⟩
@[inline] def b2FinT1 (w : MacroRow EF) (j : Fin 8) : EF := w 1 ⟨j.val, by omega⟩
@[inline] def b2FinHInHi (w : MacroRow EF) (j : Fin 8) : EF := w 1 ⟨8 + j.val, by omega⟩
@[inline] def b2FinHOutLo (w : MacroRow EF) (j : Fin 8) : EF := w 2 ⟨j.val, by omega⟩
@[inline] def b2FinHOutHi (w : MacroRow EF) (j : Fin 8) : EF := w 3 ⟨j.val, by omega⟩

/-- Complete `B2Init` + `B2Fin` algebraic constraint residuals (`whir-d2-interface-spec.md` §1.2 & §1.6):
- `s_B_init * f0 * (f0 - 1) = 0` (degree 3)
- `s_B_init * x_4 = 0`, `s_B_fin * (1 - x_4) = 0` (degree 2, half-round parity)
- `B2Init` `c2[0..7] = IV[L ^ 2][0..7]` (8 constraints)
- `B2Init` `d2[0..7]` on `L = 0` (`IV[7]`), `L = 1` (`d2[4..7] = IV[4][4..7]`),
  `L = 2` (`IV[5]`), `L = 3` (`(1 - f0)*IV[6] + f0*(255 - IV[6])`) (28 constraints).
All have individual variable degree `≤ 4` (outer sumcheck `eq * res` has degree `≤ 5`)! -/
def b2BoundaryResiduals (xHi : Array EF) (w : MacroRow EF) : List EF :=
  let sBI := selBInit w
  let sBF := selBFin w
  let f0 := b2InitF0 w
  let x2 := xHi.getD 0 0
  let x3 := xHi.getD 1 0
  let x4 := h0OfBits xHi
  let eL0 := eqLane ⟨0, by decide⟩ x2 x3
  let eL1 := eqLane ⟨1, by decide⟩ x2 x3
  let eL2 := eqLane ⟨2, by decide⟩ x2 x3
  let eL3 := eqLane ⟨3, by decide⟩ x2 x3
  let c2IvRes := (List.finRange 8).map fun j =>
    let ivExpect :=
      eL0 * fieldOfNat (ivByteNat 2 j) +
      eL1 * fieldOfNat (ivByteNat 3 j) +
      eL2 * fieldOfNat (ivByteNat 0 j) +
      eL3 * fieldOfNat (ivByteNat 1 j)
    sBI * (gC2 w j - ivExpect)
  let d2IvRes := (List.finRange 8).flatMap fun j =>
    let iv6j : EF := fieldOfNat (ivByteNat 6 j)
    let invIv6j : EF := fieldOfNat (255 - ivByteNat 6 j)
    let expected6 := ((1 : EF) - f0) * iv6j + f0 * invIv6j
    let r0 := sBI * eL0 * (gD2 w j - fieldOfNat (ivByteNat 7 j))
    let r2 := sBI * eL2 * (gD2 w j - fieldOfNat (ivByteNat 5 j))
    let r3 := sBI * eL3 * (gD2 w j - expected6)
    if j.val >= 4 then
      [r0, sBI * eL1 * (gD2 w j - fieldOfNat (ivByteNat 4 j)), r2, r3]
    else
      [r0, r2, r3]
  [sBI * x4, sBF * ((1 : EF) - x4), sBI * f0 * (f0 - 1)] ++ c2IvRes ++ d2IvRes

/-- Exact Rust-order `B2Init` + `B2Fin` + P0-1 predecessor boundary residuals
(matching `whir_ver_air.rs:407-436` & `gadgets.rs:668-695` term-for-term in `zeta`-fold order!). -/
def b2BoundaryWithPredResiduals (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  let sBI := selBInit w
  let sBF := selBFin w
  let f0 := b2InitF0 w
  let x2 := xHi.getD 0 0
  let x3 := xHi.getD 1 0
  let x4 := h0OfBits xHi
  let eL0 := eqLane ⟨0, by decide⟩ x2 x3
  let eL1 := eqLane ⟨1, by decide⟩ x2 x3
  let eL2 := eqLane ⟨2, by decide⟩ x2 x3
  let eL3 := eqLane ⟨3, by decide⟩ x2 x3
  let c2IvRes := (List.finRange 8).map fun j =>
    let ivExpect :=
      eL0 * fieldOfNat (ivByteNat 2 j) +
      eL1 * fieldOfNat (ivByteNat 3 j) +
      eL2 * fieldOfNat (ivByteNat 0 j) +
      eL3 * fieldOfNat (ivByteNat 1 j)
    sBI * (gC2 w j - ivExpect)
  let d2IvRes := (List.finRange 8).flatMap fun j =>
    let iv6j : EF := fieldOfNat (ivByteNat 6 j)
    let invIv6j : EF := fieldOfNat (255 - ivByteNat 6 j)
    let expected6 := ((1 : EF) - f0) * iv6j + f0 * invIv6j
    let r0 := sBI * eL0 * (gD2 w j - fieldOfNat (ivByteNat 7 j))
    let r2 := sBI * eL2 * (gD2 w j - fieldOfNat (ivByteNat 5 j))
    let r3 := sBI * eL3 * (gD2 w j - expected6)
    if j.val >= 4 then
      [r0, sBI * eL1 * (gD2 w j - fieldOfNat (ivByteNat 4 j)), r2, r3]
    else
      [r0, r2, r3]
  [sBI * x4, sBF * ((1 : EF) - x4)] ++ b2FinPredResiduals w sIn ++
    [sBI * f0 * (f0 - 1)] ++ c2IvRes ++ d2IvRes

end B2Boundary

/-- Pack the 16 `B2Init` interactions into 16 leaves (`whir-d2-interface-spec.md` §1.6 & §2.2):
- `j = 0..3`: 8 `TAG_XOR(a2[k], 0, a2[k])` byte checks (`2`/leaf)
- `j = 4..7`: 4 **single** `TAG_XOR(IV4[j-4], t_lo[j-4], d2[j-4])` with numerator `eL1`
  (`0` on `L ≠ 1`, `+1` on `L = 1`, keeping individual degree in `x_2` strictly `≤ 3`)
- `j = 8`: 2 `TAG_B2_IN` emissions (`half = 0` at `L`, `half = 1` at `(L+1)&3`)
- `j = 9`: 2 `TAG_B2_HCARRY` emissions (`-1`, `half = 0` at `L`, `half = 1` at `(L+1)&3`)
- `j = 10..15`: `(0, 1)`. -/
def b2InitLeaves (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let hInit := halfRoundOfBits xHi
  let lane := laneOfBits xHi
  let laneP1 := laneRotP1OfBits xHi
  let eL1 := eqLane ⟨1, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0)
  let tLo32 := b2InitTLo32 w
  let f0 := b2InitF0 w
  let a2Pairs := Array.ofFn (n := 4) fun k =>
    let j0 : Fin 8 := ⟨2 * k.val, by omega⟩
    let j1 : Fin 8 := ⟨2 * k.val + 1, by omega⟩
    let i0 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [gA2 w j0, GoldilocksExt5.zero, gA2 w j0]⟩
    let i1 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [gA2 w j1, GoldilocksExt5.zero, gA2 w j1]⟩
    leafOfTwo alphaLu i0 i1
  let iv4Singles := Array.ofFn (n := 4) fun k =>
    let k8 : Fin 8 := ⟨k.val, by omega⟩
    let ik : BusInteraction GoldilocksExt5 :=
      ⟨eL1, busFingerprint betaBus tagXor [ivByteExt5 4 k8, b2InitTLoByte w k, gD2 w k8]⟩
    leafOfOne alphaLu ik
  let b2In0 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2In
      [hInit, lane, GoldilocksExt5.zero, lo32 (gA2 w), hi32 (gA2 w), tLo32, f0]⟩
  let b2In1 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2In
      [hInit, laneP1, GoldilocksExt5.one, lo32 (gB2 w), hi32 (gB2 w), tLo32, f0]⟩
  let hCarry0 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2HCarry
      [hInit, lane, GoldilocksExt5.zero, lo32 (gA2 w), hi32 (gA2 w)]⟩
  let hCarry1 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2HCarry
      [hInit, laneP1, GoldilocksExt5.one, lo32 (gB2 w), hi32 (gB2 w)]⟩
  let l8 := leafOfTwo alphaLu b2In0 b2In1
  let l9 := leafOfTwo alphaLu hCarry0 hCarry1
  let tail := Array.replicate 6 emptyLeaf
  a2Pairs ++ iv4Singles ++ #[l8, l9] ++ tail

/-- Pack the 35 `B2Fin` interactions into 16 leaves (`whir-d2-interface-spec.md` §1.6 & §2.2):
- `j = 0..12`: `26` `TAG_XOR` (pairs)
- `j = 13..14`: `6` `TAG_XOR` (triples)
- `j = 15`: triple of `+1` `TAG_B2_HCARRY(half=0)`, `+1` `TAG_B2_HCARRY(half=1)`,
  and `-1` `TAG_B2_OUT(h(g) - 25, L, h_out_lo, h_out_hi)`. -/
def b2FinLeaves (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    Array (GoldilocksExt5 × GoldilocksExt5) :=
  let hInit := (halfRoundOfBits xHi).sub (ext5OfNat 25)
  let lane := laneOfBits xHi
  let xors0 := Array.ofFn (n := 8) fun j =>
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sIn.aIn j, sIn.cIn j, b2FinT0 w j]⟩
  let xors1 := Array.ofFn (n := 8) fun j =>
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sIn.bIn j, sIn.dIn j, b2FinT1 w j]⟩
  let xors2 := Array.ofFn (n := 8) fun j =>
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b2FinHInLo w j, b2FinT0 w j, b2FinHOutLo w j]⟩
  let xors3 := Array.ofFn (n := 8) fun j =>
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b2FinHInHi w j, b2FinT1 w j, b2FinHOutHi w j]⟩
  let allXors : Array (BusInteraction GoldilocksExt5) := xors0 ++ xors1 ++ xors2 ++ xors3
  let pairs := Array.ofFn (n := 13) fun j =>
    leafOfTwo alphaLu allXors[2 * j.val]! allXors[2 * j.val + 1]!
  let l13 := leafOfThree alphaLu allXors[26]! allXors[27]! allXors[28]!
  let l14 := leafOfThree alphaLu allXors[29]! allXors[30]! allXors[31]!
  let hCarry0 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2HCarry
      [hInit, lane, GoldilocksExt5.zero, lo32 (b2FinHInLo w), hi32 (b2FinHInLo w)]⟩
  let hCarry1 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2HCarry
      [hInit, lane, GoldilocksExt5.one, lo32 (b2FinHInHi w), hi32 (b2FinHInHi w)]⟩
  let outMult := w 0 17
  let b2Out : BusInteraction GoldilocksExt5 :=
    ⟨outMult.neg, busFingerprint betaBus tagB2Out
      [hInit, lane, lo32 (b2FinHOutLo w), hi32 (b2FinHOutLo w),
       lo32 (b2FinHOutHi w), hi32 (b2FinHOutHi w)]⟩
  let l15 := leafOfThree alphaLu hCarry0 hCarry1 b2Out
  pairs ++ #[l13, l14, l15]

/-! ## 5. Algebraic `ByteXorLut(2^16)` & `Carry4Lut(81)` Virtual Constant Tables (§1.7) -/

/-- Algebraic `ByteXorLut(2^16)` triple `(u_j(g), v_j(g), w_j(g))` computed purely from the
12 LSB hypercube bits `xHi[0..11]` (`= x_2..x_{13}`) for `j ∈ Fin 16` (`whir-d2-interface-spec.md` §1.7):
- `u_j(g) = ∑_{k=0}^7 2^k * x_{6+k}` (`= (g >> 4) & 0xFF`)
- `v_j(g) = j + ∑_{k=0}^3 2^{4+k} * x_{2+k}` (`= ((g & 0xF) << 4) | j`)
- `w_j(g) = ∑_{k=0}^3 2^k * (if (j>>k)&1 == 1 then 1 - x_{6+k} else x_{6+k})`
          `+ ∑_{k=0}^3 2^{4+k} * (x_{10+k} + x_{2+k} - 2 * x_{10+k} * x_{2+k})`.
Individual variable degree is `1` in every `x_i`; zero witness columns! -/
def xorLutTriple {EF : Type} [FieldOps EF] (xHi : Array EF) (j : Fin 16) : EF × EF × EF :=
  let two : EF := (1 : EF) + (1 : EF)
  let x := fun idx : Nat => xHi.getD idx 0
  -- xHi[0..3] = x_2..x_5, xHi[4..11] = x_6..x_13
  let u : EF :=
    x 4 + fieldOfNat 2 * x 5 + fieldOfNat 4 * x 6 + fieldOfNat 8 * x 7 +
    fieldOfNat 16 * x 8 + fieldOfNat 32 * x 9 + fieldOfNat 64 * x 10 + fieldOfNat 128 * x 11
  let v : EF :=
    fieldOfNat j.val +
    fieldOfNat 16 * x 0 + fieldOfNat 32 * x 1 + fieldOfNat 64 * x 2 + fieldOfNat 128 * x 3
  let bitXorConst := fun (k : Nat) (xk : EF) =>
    if (j.val >>> k) % 2 == 1 then (1 : EF) - xk else xk
  let bitXorVar := fun (a b : EF) => a + b - two * a * b
  let w : EF :=
    bitXorConst 0 (x 4) +
    fieldOfNat 2 * bitXorConst 1 (x 5) +
    fieldOfNat 4 * bitXorConst 2 (x 6) +
    fieldOfNat 8 * bitXorConst 3 (x 7) +
    fieldOfNat 16 * bitXorVar (x 8) (x 0) +
    fieldOfNat 32 * bitXorVar (x 9) (x 1) +
    fieldOfNat 64 * bitXorVar (x 10) (x 2) +
    fieldOfNat 128 * bitXorVar (x 11) (x 3)
  (u, v, w)

/-- `Carry4Lut(81)` Boolean bit constraints on `s_Lut = s_T * s_Lut_sub` (`Bank 1, Cols 0..7`,
degree `4` → outer sumcheck degree `5`):
`s_T * s_Lut_sub * b_k * (b_k - 1) = 0` for `k = 0..7`, guaranteeing
`c_r = b_{2r} + b_{2r+1} ∈ {0, 1, 2}` on every `s_Lut` row without restricting `s_M0..s_M3`/`s_Drv`! -/
def carry4TableResiduals {EF : Type} [FieldOps EF] (w : MacroRow EF) : List EF :=
  let sLut := selT w * selSubLut w
  (List.finRange 8).map fun k =>
    let bk := w 1 ⟨k.val, by omega⟩
    sLut * bk * (bk - 1)

/-- RFC 7693 `BLAKE2b` message schedule permutation `BLAKE2B_SIGMA[r][idx]` for round `r ∈ 0..11`,
slot `idx ∈ 0..15` (`r % 10` wrap). -/
def blake2bSigma (r idx : Nat) : Fin 16 :=
  let table : Array (Array Nat) := #[
    #[ 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15],
    #[14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3],
    #[11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4],
    #[ 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8],
    #[ 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13],
    #[ 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9],
    #[12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11],
    #[13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10],
    #[ 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5],
    #[10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0]
  ]
  let v := (table.getD (r % 10) #[]).getD (idx % 16) 0
  ⟨v % 16, Nat.mod_lt _ (by decide)⟩

/-- `MsgSchedule` `s_M{q}` (`q ∈ Fin 4`, covering 3 rounds `3q..3q+2`) 16-leaf PAIRS-ONLY pack
(`whir-d2-interface-spec.md` §2.2, `32` terms = `16` pairs, `deg_W(D) = 2` → outer deg `5`):
- `W[0][0..15] = m_lo[0..15]`, `W[1][0..15] = m_hi[0..15]`, `W[2][0] = h_init`.
- `j = 0..11`: 24 × `-1` `TAG_MSG_PAIR(h_init + 2*r + 1 + step, L, m_lo[s0], m_hi[s0], m_lo[s1], m_hi[s1])`
  for `r ∈ {3q, 3q+1, 3q+2}`, `step ∈ {0 (Col), 1 (Diag)}`, `L ∈ {0..3}` (pairs of adjacent lanes).
- `j = 12..15`: 8 × `+1` 2-word `TAG_U64_PACK(8*h_init + p, m_lo[2p], m_hi[2p], m_lo[2p+1], m_hi[2p+1], 0)`
  (`p = 0..7`, pairs). -/
def msgScheduleLeaves (q : Fin 4) (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let hInit := w 2 0
  let mLo := fun idx : Fin 16 => w 0 ⟨idx.val, by omega⟩
  let mHi := fun idx : Fin 16 => w 1 ⟨idx.val, by omega⟩
  let negOne := GoldilocksExt5.one.neg
  let c8 := ext5OfNat 8
  let msgLeaves := Array.ofFn (n := 12) fun j =>
    -- j = 4*dr + 2*step + pairIdx (dr ∈ 0..2, step ∈ 0..1, pairIdx ∈ 0..1 → lanes 2*pairIdx, 2*pairIdx+1)
    let dr := j.val / 4
    let rem := j.val % 4
    let step := rem / 2
    let pairIdx := rem % 2
    let r := 3 * q.val + dr
    let hStep := hInit.add (ext5OfNat (2 * r + 1 + step))
    let l0 := 2 * pairIdx
    let l1 := 2 * pairIdx + 1
    let idx0x := blake2bSigma r (8 * step + 2 * l0)
    let idx0y := blake2bSigma r (8 * step + 2 * l0 + 1)
    let idx1x := blake2bSigma r (8 * step + 2 * l1)
    let idx1y := blake2bSigma r (8 * step + 2 * l1 + 1)
    let i0 : BusInteraction GoldilocksExt5 :=
      ⟨negOne, busFingerprint betaBus tagMsgPair
        [hStep, ext5OfNat l0, mLo idx0x, mHi idx0x, mLo idx0y, mHi idx0y]⟩
    let i1 : BusInteraction GoldilocksExt5 :=
      ⟨negOne, busFingerprint betaBus tagMsgPair
        [hStep, ext5OfNat l1, mLo idx1x, mHi idx1x, mLo idx1y, mHi idx1y]⟩
    leafOfTwo alphaLu i0 i1
  let packLeaves := Array.ofFn (n := 4) fun k =>
    let p0 := 2 * k.val
    let p1 := 2 * k.val + 1
    let w0a : Fin 16 := ⟨2 * p0, by omega⟩
    let w0b : Fin 16 := ⟨2 * p0 + 1, by omega⟩
    let w1a : Fin 16 := ⟨2 * p1, by omega⟩
    let w1b : Fin 16 := ⟨2 * p1 + 1, by omega⟩
    let id0 := (c8.mul hInit).add (ext5OfNat p0)
    let id1 := (c8.mul hInit).add (ext5OfNat p1)
    let i0 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagU64Pack
        [id0, mLo w0a, mHi w0a, mLo w0b, mHi w0b]⟩
    let i1 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagU64Pack
        [id1, mLo w1a, mHi w1a, mLo w1b, mHi w1b]⟩
    leafOfTwo alphaLu i0 i1
  msgLeaves ++ packLeaves

/-- Multilinear `DomH0Lut(32)` tuple `(dom_id, h6_lo, h6_hi, h7_lo, h7_hi)` evaluated from
`xHi[0..4]` (`whir-d2-interface-spec.md` §7 + `#1242` fix).
Every entry `d ∈ 0..31` maps `domD := if d < numBlake2bDomains then d else 0` to genuine
`(domD, lo32(H0[6]), hi32(H0[6]), lo32(H0[7]), hi32(H0[7]))`, so ZERO forged `(0,0,0,0,0)`
tuple can ever be supplied by `s_Lut`! -/
def domH0LutTuple {EF : Type} [FieldOps EF] (xHi : Array EF) : EF × EF × EF × EF × EF :=
  let eqBitF := fun (r : EF) (bit : Bool) => if bit then r else (1 : EF) - r
  let x := fun idx : Nat => xHi.getD idx 0
  let evalEntry (d : Nat) : EF × EF × EF × EF × EF :=
    let w :=
      eqBitF (x 0) ((d >>> 0) % 2 == 1) *
      eqBitF (x 1) ((d >>> 1) % 2 == 1) *
      eqBitF (x 2) ((d >>> 2) % 2 == 1) *
      eqBitF (x 3) ((d >>> 3) % 2 == 1) *
      eqBitF (x 4) ((d >>> 4) % 2 == 1)
    let domD := if d < numBlake2bDomains then d else 0
    let h0 := blake2bDomainH0 domD
    (w * fieldOfNat domD,
     w * fieldOfNat (h0.w6.toNat % 2 ^ 32),
     w * fieldOfNat (h0.w6.toNat / 2 ^ 32),
     w * fieldOfNat (h0.w7.toNat % 2 ^ 32),
     w * fieldOfNat (h0.w7.toNat / 2 ^ 32))
  (List.range 32).foldl
    (fun (a0, a1, a2, a3, a4) d =>
      let (e0, e1, e2, e3, e4) := evalEntry d
      (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4))
    (0, 0, 0, 0, 0)

/-- Pack the `s_Lut` virtual constant-table supply interactions (`ByteXorLut(2^16)` +
`DomH0Lut(32)` + `Carry4Lut(81)`; dead `ConstExt5Lut(8)` REMOVED per Helium QC P0-2 & P2-1!)
into 16 PAIRS-ONLY leaves (`whir-d2-interface-spec.md` §1.7, §2.2, §7 & `gadgets.rs:1296-1315`):
- `j = 0..13`: `-w[0][j] / (α - fp_xor_j)` (singles, pure `TAG_XOR`)
- `j = 14`: pair of `-w[0][14]` `TAG_XOR` + `-w[1][9]` `TAG_V7_CIRC` (`DomH0Lut(32)`)
- `j = 15`: pair of `-w[0][15]` `TAG_XOR` + `-w[1][8]` `TAG_CARRY4` (`Carry4Lut(81)`).
Every leaf has `deg_W(D_j) ≤ 2`, so `eq * s_T * s_Lut_sub * D_j` has strict degree `≤ 5`! -/
def tableLeaves (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let mkXor (j : Fin 16) : BusInteraction GoldilocksExt5 :=
    let (u, v, wv) := xorLutTriple xHi j
    let mult := (w 0 ⟨j.val, by omega⟩).neg
    ⟨mult, busFingerprint betaBus tagXor [u, v, wv]⟩
  let first14 := Array.ofFn (n := 14) fun j =>
    leafOfOne alphaLu (mkXor ⟨j.val, by omega⟩)
  let (domId, h6Lo, h6Hi, h7Lo, h7Hi) := domH0LutTuple xHi
  let domInter : BusInteraction GoldilocksExt5 :=
    ⟨(w 1 9).neg, busFingerprint betaBus tagV7Circ
      [GoldilocksExt5.zero, domId, h6Lo, h6Hi, h7Lo, h7Hi]⟩
  let l14 := leafOfTwo alphaLu (mkXor ⟨14, by decide⟩) domInter
  let c0 := (w 1 0).add (w 1 1)
  let c1 := (w 1 2).add (w 1 3)
  let c2 := (w 1 4).add (w 1 5)
  let c3 := (w 1 6).add (w 1 7)
  let multC4 := (w 1 8).neg
  let c4Inter : BusInteraction GoldilocksExt5 :=
    ⟨multC4, busFingerprint betaBus tagCarry4 [c0, c1, c2, c3]⟩
  let l15 := leafOfTwo alphaLu (mkXor ⟨15, by decide⟩) c4Inter
  first14 ++ #[l14, l15]

/-- Combined `Blake2b512Chip` + global selector + `s_T` sub-selector + `Carry4Lut` constraint
residuals for one macro-row (including P0-1 predecessor-row-type constraints; all individual
degrees `≤ 4`; outer sumcheck `eq * res` is strictly degree `≤ 5`). -/
def blake2bAirResiduals {EF : Type} [FieldOps EF] (inv2_32 : EF) (xHi : Array EF)
    (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  globalSelectorResiduals w ++
  sTSubSelectorResiduals w ++
  gCallResiduals inv2_32 w sIn ++
  b2BoundaryWithPredResiduals xHi w sIn ++
  carry4TableResiduals w

/-- `CoreChipAir` v2 `s_T` sub-selector residuals using `selTCore` (P2-1: `s_E` removed, `W[3][18] = 0`). -/
def coreSTSubSelectorResiduals {EF : Type} [FieldOps EF] (w : MacroRow EF) : List EF :=
  let sT := selTCore w
  let sSum := selTSubSum w
  let bools := (List.finRange 13).map fun k =>
    let sk := selTSub w k
    sT * sk * (sk - 1)
  bools ++ [sT * sSum * (sSum - 1)]

/-- `CoreChipAir` v2 `Carry4Lut` Boolean constraints using `selTCore` (P2-1). -/
def coreCarry4TableResiduals {EF : Type} [FieldOps EF] (w : MacroRow EF) : List EF :=
  let sLut := selTCore w * selSubLut w
  (List.finRange 8).map fun k =>
    let bk := w 1 ⟨k.val, by omega⟩
    sLut * bk * (bk - 1)

/-- Combined `CoreChipAir` v2 `Blake2b512Chip` + global selector (`W[3][18] = 0`, P2-1) +
`s_T` sub-selector + P0-1 predecessor constraints + `Carry4Lut` residuals (matching `gadgets.rs`!). -/
def coreBlake2bAirResiduals {EF : Type} [FieldOps EF] (inv2_32 : EF) (xHi : Array EF)
    (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  coreGlobalSelectorResiduals w ++
  coreSTSubSelectorResiduals w ++
  gCallResiduals inv2_32 w sIn ++
  b2BoundaryWithPredResiduals xHi w sIn ++
  coreCarry4TableResiduals w

end Cryptix.CertiWHIR.Blake2b512Air
