import Cryptix.CertiFRI.Merkle
import Cryptix.CertiFRI.P3.Pruned
import Cryptix.CertiFRI.P3.Blake2b
import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiFRI.Stark.VerifierZk

/-!
# 8-Way Batched `BLAKE2b-512` Merkle Tree Builder & MMCS Verifier Parity

Pure-Lean (`Init`-only, zero Mathlib, zero `partial`, zero FFI) 8-way vertical
`BLAKE2b-512` compression kernel and multi-matrix Merkle tree builder matching
`Cryptix.CertiFRI.P3.V7Transcript` (`Blake2bDomain`), `Cryptix.CertiFRI.Merkle`,
`Cryptix.CertiFRI.P3.prunedMmcs`, and `Cryptix.CertiFRI.Stark.hidingMmcs`
bit-for-bit!

## Architecture (Designed for `IxCC` `blake2b512_compress_8way_zmm` Lowering)

* `Vec8U64` packs 8 independent 64-bit lanes vertically, matching one AVX-512
  `zmm` register (`vpaddq`, `vpxorq`, `vprorqImm 32/24/16/63`).
* `compress8Way` executes 8 independent RFC 7693 `BLAKE2b-512` compressions in
  lockstep. We prove `compress8Way_lane_eq` algebraically in the Lean kernel:
  every lane `l ∈ Fin 8` equals `Cryptix.CertiFRI.P3.Blake2b.compress` for ALL
  inputs!
* `MerkleTree8Way` supports both:
  - **Protocol `v7` (transparent):** `Blake2bDomain.v7MerkleLeaf` /
    `Blake2bDomain.v7MerkleCompress`, unsalted 64-byte digests.
  - **Protocol `v7-zk` (hiding):** `Blake2bDomain.v7ZkMerkleLeaf` /
    `Blake2bDomain.v7ZkMerkleCompress`, 64-byte keyed leaf salts
    (`deriveV7LeafSalt`, `personal = "ix/v7zk/salt\0\0\0\0"`) appended as
    `payload || salt_64B`.
* `openMultiPruned` and `openMultiHiding` emit exact `PrunedPaths Digest64` and
  `HidingMultiProof Salt64 (PrunedPaths Digest64)` verified directly by
  `Cryptix.CertiFRI.P3.prunedMmcs` and `Cryptix.CertiFRI.Stark.hidingMmcs`.
-/

namespace Cryptix.Merkle.Blake2b8Way

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7

/-! ## 8-Way Vertical `UInt64` Vector (`zmm` Lane Layout) -/

/-- Eight independent 64-bit words packed vertically (matching one AVX-512 `zmm` register). -/
structure Vec8U64 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  l6 : UInt64
  l7 : UInt64
  deriving DecidableEq, Inhabited, Repr

namespace Vec8U64

/-- Broadcast a scalar `UInt64` across all 8 lanes. -/
@[inline] def splat (x : UInt64) : Vec8U64 :=
  ⟨x, x, x, x, x, x, x, x⟩

/-- Extract lane `k : Fin 8`. -/
@[inline] def lane (v : Vec8U64) : Fin 8 → UInt64
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1
  | ⟨2, _⟩ => v.l2
  | ⟨3, _⟩ => v.l3
  | ⟨4, _⟩ => v.l4
  | ⟨5, _⟩ => v.l5
  | ⟨6, _⟩ => v.l6
  | ⟨7, _⟩ => v.l7

/-- Lane-wise 64-bit wrapping addition (`vpaddq`). -/
@[inline] def add (a b : Vec8U64) : Vec8U64 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3,
   a.l4 + b.l4, a.l5 + b.l5, a.l6 + b.l6, a.l7 + b.l7⟩

/-- Lane-wise 64-bit XOR (`vpxorq`). -/
@[inline] def xor (a b : Vec8U64) : Vec8U64 :=
  ⟨a.l0 ^^^ b.l0, a.l1 ^^^ b.l1, a.l2 ^^^ b.l2, a.l3 ^^^ b.l3,
   a.l4 ^^^ b.l4, a.l5 ^^^ b.l5, a.l6 ^^^ b.l6, a.l7 ^^^ b.l7⟩

/-- Lane-wise 64-bit rotate-right (`vprorqImm n`). -/
@[inline] def rotr (a : Vec8U64) (n : UInt64) : Vec8U64 :=
  ⟨rotR64 a.l0 n, rotR64 a.l1 n, rotR64 a.l2 n, rotR64 a.l3 n,
   rotR64 a.l4 n, rotR64 a.l5 n, rotR64 a.l6 n, rotR64 a.l7 n⟩

theorem lane_splat (x : UInt64) (k : Fin 8) : (splat x).lane k = x := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem lane_add (a b : Vec8U64) (k : Fin 8) : (add a b).lane k = a.lane k + b.lane k := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem lane_xor (a b : Vec8U64) (k : Fin 8) : (xor a b).lane k = a.lane k ^^^ b.lane k := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem lane_rotr (a : Vec8U64) (n : UInt64) (k : Fin 8) :
    (rotr a n).lane k = rotR64 (a.lane k) n := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

end Vec8U64

/-! ## 8-Way Vertical `BLAKE2b-512` Compression Kernel -/

/-- Eight `Digest64` states transposed into 8 vertical `Vec8U64` words. -/
structure Digest8Way where
  w0 : Vec8U64
  w1 : Vec8U64
  w2 : Vec8U64
  w3 : Vec8U64
  w4 : Vec8U64
  w5 : Vec8U64
  w6 : Vec8U64
  w7 : Vec8U64
  deriving DecidableEq, Inhabited

/-- Eight 128-byte `BLAKE2b` blocks transposed into 16 vertical `Vec8U64` words. -/
structure Block8Way where
  m0 : Vec8U64
  m1 : Vec8U64
  m2 : Vec8U64
  m3 : Vec8U64
  m4 : Vec8U64
  m5 : Vec8U64
  m6 : Vec8U64
  m7 : Vec8U64
  m8 : Vec8U64
  m9 : Vec8U64
  m10 : Vec8U64
  m11 : Vec8U64
  m12 : Vec8U64
  m13 : Vec8U64
  m14 : Vec8U64
  m15 : Vec8U64
  deriving DecidableEq, Inhabited

/-- Eight 16-word `BLAKE2b` compression working states packed vertically. -/
structure State8Way where
  v0 : Vec8U64
  v1 : Vec8U64
  v2 : Vec8U64
  v3 : Vec8U64
  v4 : Vec8U64
  v5 : Vec8U64
  v6 : Vec8U64
  v7 : Vec8U64
  v8 : Vec8U64
  v9 : Vec8U64
  v10 : Vec8U64
  v11 : Vec8U64
  v12 : Vec8U64
  v13 : Vec8U64
  v14 : Vec8U64
  v15 : Vec8U64
  deriving DecidableEq, Inhabited

/-- Broadcast one `Digest64` (e.g. `Blake2bDomain.initState`) across all 8 lanes. -/
def Digest8Way.splat (d : Digest64) : Digest8Way :=
  ⟨Vec8U64.splat d.w0, Vec8U64.splat d.w1, Vec8U64.splat d.w2, Vec8U64.splat d.w3,
   Vec8U64.splat d.w4, Vec8U64.splat d.w5, Vec8U64.splat d.w6, Vec8U64.splat d.w7⟩

/-- Extract lane `k : Fin 8` as a scalar `Digest64`. -/
def Digest8Way.lane (d : Digest8Way) (k : Fin 8) : Digest64 :=
  ⟨d.w0.lane k, d.w1.lane k, d.w2.lane k, d.w3.lane k,
   d.w4.lane k, d.w5.lane k, d.w6.lane k, d.w7.lane k⟩

/-- Transpose 8 scalar `Digest64`s into a `Digest8Way`. -/
def Digest8Way.pack (d0 d1 d2 d3 d4 d5 d6 d7 : Digest64) : Digest8Way :=
  ⟨⟨d0.w0, d1.w0, d2.w0, d3.w0, d4.w0, d5.w0, d6.w0, d7.w0⟩,
   ⟨d0.w1, d1.w1, d2.w1, d3.w1, d4.w1, d5.w1, d6.w1, d7.w1⟩,
   ⟨d0.w2, d1.w2, d2.w2, d3.w2, d4.w2, d5.w2, d6.w2, d7.w2⟩,
   ⟨d0.w3, d1.w3, d2.w3, d3.w3, d4.w3, d5.w3, d6.w3, d7.w3⟩,
   ⟨d0.w4, d1.w4, d2.w4, d3.w4, d4.w4, d5.w4, d6.w4, d7.w4⟩,
   ⟨d0.w5, d1.w5, d2.w5, d3.w5, d4.w5, d5.w5, d6.w5, d7.w5⟩,
   ⟨d0.w6, d1.w6, d2.w6, d3.w6, d4.w6, d5.w6, d6.w6, d7.w6⟩,
   ⟨d0.w7, d1.w7, d2.w7, d3.w7, d4.w7, d5.w7, d6.w7, d7.w7⟩⟩

/-- Extract lane `k : Fin 8` of a `Block8Way` as a scalar `Blake2b.Block`. -/
def Block8Way.lane (b : Block8Way) (k : Fin 8) : Block :=
  ⟨b.m0.lane k, b.m1.lane k, b.m2.lane k, b.m3.lane k,
   b.m4.lane k, b.m5.lane k, b.m6.lane k, b.m7.lane k,
   b.m8.lane k, b.m9.lane k, b.m10.lane k, b.m11.lane k,
   b.m12.lane k, b.m13.lane k, b.m14.lane k, b.m15.lane k⟩

/-- Transpose 8 scalar `Blake2b.Block`s into a `Block8Way`. -/
def Block8Way.pack (b0 b1 b2 b3 b4 b5 b6 b7 : Block) : Block8Way :=
  ⟨⟨b0.m0, b1.m0, b2.m0, b3.m0, b4.m0, b5.m0, b6.m0, b7.m0⟩,
   ⟨b0.m1, b1.m1, b2.m1, b3.m1, b4.m1, b5.m1, b6.m1, b7.m1⟩,
   ⟨b0.m2, b1.m2, b2.m2, b3.m2, b4.m2, b5.m2, b6.m2, b7.m2⟩,
   ⟨b0.m3, b1.m3, b2.m3, b3.m3, b4.m3, b5.m3, b6.m3, b7.m3⟩,
   ⟨b0.m4, b1.m4, b2.m4, b3.m4, b4.m4, b5.m4, b6.m4, b7.m4⟩,
   ⟨b0.m5, b1.m5, b2.m5, b3.m5, b4.m5, b5.m5, b6.m5, b7.m5⟩,
   ⟨b0.m6, b1.m6, b2.m6, b3.m6, b4.m6, b5.m6, b6.m6, b7.m6⟩,
   ⟨b0.m7, b1.m7, b2.m7, b3.m7, b4.m7, b5.m7, b6.m7, b7.m7⟩,
   ⟨b0.m8, b1.m8, b2.m8, b3.m8, b4.m8, b5.m8, b6.m8, b7.m8⟩,
   ⟨b0.m9, b1.m9, b2.m9, b3.m9, b4.m9, b5.m9, b6.m9, b7.m9⟩,
   ⟨b0.m10, b1.m10, b2.m10, b3.m10, b4.m10, b5.m10, b6.m10, b7.m10⟩,
   ⟨b0.m11, b1.m11, b2.m11, b3.m11, b4.m11, b5.m11, b6.m11, b7.m11⟩,
   ⟨b0.m12, b1.m12, b2.m12, b3.m12, b4.m12, b5.m12, b6.m12, b7.m12⟩,
   ⟨b0.m13, b1.m13, b2.m13, b3.m13, b4.m13, b5.m13, b6.m13, b7.m13⟩,
   ⟨b0.m14, b1.m14, b2.m14, b3.m14, b4.m14, b5.m14, b6.m14, b7.m14⟩,
   ⟨b0.m15, b1.m15, b2.m15, b3.m15, b4.m15, b5.m15, b6.m15, b7.m15⟩⟩

/-- All-zero 8-way block. -/
def Block8Way.zero : Block8Way :=
  let z := Vec8U64.splat 0
  ⟨z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z⟩

/-- Extract lane `k : Fin 8` of a `State8Way` as a scalar `Blake2b.State`. -/
def State8Way.lane (s : State8Way) (k : Fin 8) : Blake2b.State :=
  ⟨s.v0.lane k, s.v1.lane k, s.v2.lane k, s.v3.lane k,
   s.v4.lane k, s.v5.lane k, s.v6.lane k, s.v7.lane k,
   s.v8.lane k, s.v9.lane k, s.v10.lane k, s.v11.lane k,
   s.v12.lane k, s.v13.lane k, s.v14.lane k, s.v15.lane k⟩

/-- 8-way vertical RFC 7693 §3.1 quarter-round `G(a, b, c, d, x, y)`. -/
@[inline] def mix8Way (a b c d x y : Vec8U64) : Vec8U64 × Vec8U64 × Vec8U64 × Vec8U64 :=
  let a := (a.add b).add x
  let d := (d.xor a).rotr 32
  let c := c.add d
  let b := (b.xor c).rotr 24
  let a := (a.add b).add y
  let d := (d.xor a).rotr 16
  let c := c.add d
  let b := (b.xor c).rotr 63
  (a, b, c, d)

/-- 8-way RFC 7693 §2.7 message word permutation `SIGMA[r mod 10]`. -/
def sigmaBlock8Way (r : Nat) (m : Block8Way) : Block8Way :=
  match r % 10 with
  | 0 => m
  | 1 => ⟨m.m14, m.m10, m.m4, m.m8, m.m9, m.m15, m.m13, m.m6,
          m.m1, m.m12, m.m0, m.m2, m.m11, m.m7, m.m5, m.m3⟩
  | 2 => ⟨m.m11, m.m8, m.m12, m.m0, m.m5, m.m2, m.m15, m.m13,
          m.m10, m.m14, m.m3, m.m6, m.m7, m.m1, m.m9, m.m4⟩
  | 3 => ⟨m.m7, m.m9, m.m3, m.m1, m.m13, m.m12, m.m11, m.m14,
          m.m2, m.m6, m.m5, m.m10, m.m4, m.m0, m.m15, m.m8⟩
  | 4 => ⟨m.m9, m.m0, m.m5, m.m7, m.m2, m.m4, m.m10, m.m15,
          m.m14, m.m1, m.m11, m.m12, m.m6, m.m8, m.m3, m.m13⟩
  | 5 => ⟨m.m2, m.m12, m.m6, m.m10, m.m0, m.m11, m.m8, m.m3,
          m.m4, m.m13, m.m7, m.m5, m.m15, m.m14, m.m1, m.m9⟩
  | 6 => ⟨m.m12, m.m5, m.m1, m.m15, m.m14, m.m13, m.m4, m.m10,
          m.m0, m.m7, m.m6, m.m3, m.m9, m.m2, m.m8, m.m11⟩
  | 7 => ⟨m.m13, m.m11, m.m7, m.m14, m.m12, m.m1, m.m3, m.m9,
          m.m5, m.m0, m.m15, m.m4, m.m8, m.m6, m.m2, m.m10⟩
  | 8 => ⟨m.m6, m.m15, m.m14, m.m9, m.m11, m.m3, m.m0, m.m8,
          m.m12, m.m2, m.m13, m.m7, m.m1, m.m4, m.m10, m.m5⟩
  | _ => ⟨m.m10, m.m2, m.m8, m.m4, m.m7, m.m6, m.m1, m.m5,
          m.m15, m.m11, m.m9, m.m14, m.m3, m.m12, m.m13, m.m0⟩

/-- 8-way column half-round. -/
def roundCol8Way (s : State8Way) (pm : Block8Way) : State8Way :=
  let (v0, v4, v8, v12) := mix8Way s.v0 s.v4 s.v8 s.v12 pm.m0 pm.m1
  let (v1, v5, v9, v13) := mix8Way s.v1 s.v5 s.v9 s.v13 pm.m2 pm.m3
  let (v2, v6, v10, v14) := mix8Way s.v2 s.v6 s.v10 s.v14 pm.m4 pm.m5
  let (v3, v7, v11, v15) := mix8Way s.v3 s.v7 s.v11 s.v15 pm.m6 pm.m7
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- 8-way diagonal half-round. -/
def roundDiag8Way (s : State8Way) (pm : Block8Way) : State8Way :=
  let (v0, v5, v10, v15) := mix8Way s.v0 s.v5 s.v10 s.v15 pm.m8 pm.m9
  let (v1, v6, v11, v12) := mix8Way s.v1 s.v6 s.v11 s.v12 pm.m10 pm.m11
  let (v2, v7, v8, v13) := mix8Way s.v2 s.v7 s.v8 s.v13 pm.m12 pm.m13
  let (v3, v4, v9, v14) := mix8Way s.v3 s.v4 s.v9 s.v14 pm.m14 pm.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- One full 8-way BLAKE2b round at index `r`. -/
def round8Way (r : Nat) (s : State8Way) (m : Block8Way) : State8Way :=
  let pm := sigmaBlock8Way r m
  roundDiag8Way (roundCol8Way s pm) pm

/-- Run `k` 8-way BLAKE2b rounds starting at index `r`. -/
def roundsFrom8Way (r : Nat) : Nat → State8Way → Block8Way → State8Way
  | 0, s, _ => s
  | k + 1, s, m => roundsFrom8Way (r + 1) k (round8Way r s m) m

/-- Initialize 8-way compression state (`isLastMask` is `0xFFFFFFFFFFFFFFFF` or `0`). -/
def initCompressState8Way (h : Digest8Way) (tLo tHi : Vec8U64) (isLast : Bool) : State8Way :=
  let f0 := Vec8U64.splat (if isLast then 0xffffffffffffffff else 0)
  ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7,
   Vec8U64.splat iv.w0, Vec8U64.splat iv.w1, Vec8U64.splat iv.w2, Vec8U64.splat iv.w3,
   (Vec8U64.splat iv.w4).xor tLo, (Vec8U64.splat iv.w5).xor tHi,
   (Vec8U64.splat iv.w6).xor f0, Vec8U64.splat iv.w7⟩

/-- Feed-forward finalization across all 8 lanes. -/
def finalizeCompress8Way (h : Digest8Way) (v : State8Way) : Digest8Way :=
  ⟨(h.w0.xor v.v0).xor v.v8, (h.w1.xor v.v1).xor v.v9,
   (h.w2.xor v.v2).xor v.v10, (h.w3.xor v.v3).xor v.v11,
   (h.w4.xor v.v4).xor v.v12, (h.w5.xor v.v5).xor v.v13,
   (h.w6.xor v.v6).xor v.v14, (h.w7.xor v.v7).xor v.v15⟩

/-- **8-Way Vertical RFC 7693 `BLAKE2b-512` Compression Kernel:**
Computes 8 independent `BLAKE2b.compress` calls simultaneously. -/
def compress8Way (h : Digest8Way) (m : Block8Way) (tLo tHi : Vec8U64) (isLast : Bool) :
    Digest8Way :=
  finalizeCompress8Way h (roundsFrom8Way 0 12 (initCompressState8Way h tLo tHi isLast) m)

/-! ## Machine-Checked Lane-Wise Parity Proof (`compress8Way` = `Blake2b.compress`) -/

private theorem mix8Way_lane (a b c d x y : Vec8U64) (k : Fin 8) :
    let r8 := mix8Way a b c d x y
    let r1 := Blake2b.mix (a.lane k) (b.lane k) (c.lane k) (d.lane k) (x.lane k) (y.lane k)
    r8.1.lane k = r1.1 ∧ r8.2.1.lane k = r1.2.1 ∧
      r8.2.2.1.lane k = r1.2.2.1 ∧ r8.2.2.2.lane k = r1.2.2.2 := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sigmaBlock8Way_lane (r : Nat) (m : Block8Way) (k : Fin 8) :
    (sigmaBlock8Way r m).lane k = Blake2b.sigmaBlock r (m.lane k) := by
  unfold sigmaBlock8Way Blake2b.sigmaBlock
  generalize r % 10 = d
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 => rfl

private theorem roundCol8Way_lane (s : State8Way) (pm : Block8Way) (k : Fin 8) :
    (roundCol8Way s pm).lane k = Blake2b.roundCol (s.lane k) (pm.lane k) := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem roundDiag8Way_lane (s : State8Way) (pm : Block8Way) (k : Fin 8) :
    (roundDiag8Way s pm).lane k = Blake2b.roundDiag (s.lane k) (pm.lane k) := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem round8Way_lane (r : Nat) (s : State8Way) (m : Block8Way) (k : Fin 8) :
    (round8Way r s m).lane k = Blake2b.round r (s.lane k) (m.lane k) := by
  unfold round8Way Blake2b.round
  rw [roundDiag8Way_lane, roundCol8Way_lane, sigmaBlock8Way_lane]

private theorem roundsFrom8Way_lane (r n : Nat) (s : State8Way) (m : Block8Way) (k : Fin 8) :
    (roundsFrom8Way r n s m).lane k = Blake2b.roundsFrom r n (s.lane k) (m.lane k) := by
  induction n generalizing r s with
  | zero => rfl
  | succ n ih =>
    unfold roundsFrom8Way Blake2b.roundsFrom
    rw [ih, round8Way_lane]

/-- **Exact 8-way parity theorem:** For ALL inputs `(h, m, tLo, tHi, isLast)` and
every lane `k : Fin 8`, lane `k` of `compress8Way` equals scalar
`Cryptix.CertiFRI.P3.Blake2b.compress` bit-for-bit! -/
theorem compress8Way_lane_eq (h : Digest8Way) (m : Block8Way) (tLo tHi : Vec8U64)
    (isLast : Bool) (k : Fin 8) :
    (compress8Way h m tLo tHi isLast).lane k =
      Blake2b.compress (h.lane k) (m.lane k) (tLo.lane k) (tHi.lane k) isLast := by
  unfold compress8Way Blake2b.compress Blake2b.rounds12
  have hinit :
      (initCompressState8Way h tLo tHi isLast).lane k =
        Blake2b.initCompressState (h.lane k) (tLo.lane k) (tHi.lane k) isLast := by
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  have hfin : ∀ (v : State8Way),
      (finalizeCompress8Way h v).lane k = Blake2b.finalizeCompress (h.lane k) (v.lane k) := by
    intro v
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  rw [hfin, roundsFrom8Way_lane, hinit]

/-! ## 8-Way Batched Pair Compression & Equal-Length Leaf Hashing -/

/-- Compress 8 sibling pairs `(lefts[off+l], rights[off+l])` simultaneously in
one single 8-way `BLAKE2b-512` compression (`128 B` = 1 block per pair). -/
def compressPairs8WayAt (initDom : Digest64) (layer : Array Digest64) (pairOff : Nat) :
    Digest8Way :=
  let b (lane : Nat) : Block :=
    let idx := 2 * (pairOff + lane)
    pair64Block (layer.getD idx default) (layer.getD (idx + 1) default)
  let blk := Block8Way.pack (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  compress8Way (Digest8Way.splat initDom) blk (Vec8U64.splat 128) (Vec8U64.splat 0) true

/-- Compress 8 pairs `(a[off+l], b[off+l])` from two separate arrays (used for
multi-matrix height-group injection). -/
def compressTwoArrays8WayAt (initDom : Digest64) (lefts rights : Array Digest64) (off : Nat) :
    Digest8Way :=
  let b (lane : Nat) : Block :=
    pair64Block (lefts.getD (off + lane) default) (rights.getD (off + lane) default)
  let blk := Block8Way.pack (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  compress8Way (Digest8Way.splat initDom) blk (Vec8U64.splat 128) (Vec8U64.splat 0) true

/-- Push all 8 lanes of a `Digest8Way` into an output array. -/
@[inline] def pushDigest8Way (out : Array Digest64) (d : Digest8Way) : Array Digest64 :=
  (((((((out.push (d.lane ⟨0, by decide⟩)).push (d.lane ⟨1, by decide⟩)).push
    (d.lane ⟨2, by decide⟩)).push (d.lane ⟨3, by decide⟩)).push
    (d.lane ⟨4, by decide⟩)).push (d.lane ⟨5, by decide⟩)).push
    (d.lane ⟨6, by decide⟩)).push (d.lane ⟨7, by decide⟩)

/-- Compress an entire layer of `2 * numPairs` digests into `numPairs` parent
digests using 8-way batching (with scalar fallback when `numPairs < 8`). -/
def compressLayerPairs (dom : Blake2bDomain) (prev : Array Digest64) : Array Digest64 :=
  let numPairs := prev.size / 2
  let initDom := dom.initState
  let groups8 := numPairs / 8
  let rem := numPairs % 8
  let out := batchLoop initDom prev groups8 0 (Array.mkEmpty numPairs)
  tailLoop initDom prev rem (groups8 * 8) out
where
  batchLoop (initDom : Digest64) (prev : Array Digest64) :
      Nat → Nat → Array Digest64 → Array Digest64
    | 0, _, out => out
    | k + 1, pairOff, out =>
      let res := compressPairs8WayAt initDom prev pairOff
      batchLoop initDom prev k (pairOff + 8) (pushDigest8Way out res)
  tailLoop (initDom : Digest64) (prev : Array Digest64) :
      Nat → Nat → Array Digest64 → Array Digest64
    | 0, _, out => out
    | k + 1, pairOff, out =>
      let l := prev.getD (2 * pairOff) default
      let r := prev.getD (2 * pairOff + 1) default
      tailLoop initDom prev k (pairOff + 1) (out.push (hashPair64WithInit initDom l r))

/-- Compress two equal-length digest arrays element-wise `(lefts[i], rights[i])`
using 8-way batching (for multi-matrix injection). -/
def compressTwoArrays (dom : Blake2bDomain) (lefts rights : Array Digest64) : Array Digest64 :=
  let n := min lefts.size rights.size
  let initDom := dom.initState
  let groups8 := n / 8
  let rem := n % 8
  let out := batchLoop initDom lefts rights groups8 0 (Array.mkEmpty n)
  tailLoop initDom lefts rights rem (groups8 * 8) out
where
  batchLoop (initDom : Digest64) (lefts rights : Array Digest64) :
      Nat → Nat → Array Digest64 → Array Digest64
    | 0, _, out => out
    | k + 1, off, out =>
      let res := compressTwoArrays8WayAt initDom lefts rights off
      batchLoop initDom lefts rights k (off + 8) (pushDigest8Way out res)
  tailLoop (initDom : Digest64) (lefts rights : Array Digest64) :
      Nat → Nat → Array Digest64 → Array Digest64
    | 0, _, out => out
    | k + 1, off, out =>
      let l := lefts.getD off default
      let r := rights.getD off default
      tailLoop initDom lefts rights k (off + 1) (out.push (hashPair64WithInit initDom l r))

/-- Hash 8 equal-length messages of byte length `totalLen` in parallel using
`compress8Way` across all `ceil(totalLen / 128)` blocks. -/
def hashFixedLen8Way (initDom : Digest64) (totalLen : Nat)
    (m0 m1 m2 m3 m4 m5 m6 m7 : ByteArray) : Digest8Way :=
  let h0 := Digest8Way.splat initDom
  if totalLen == 0 then
    compress8Way h0 Block8Way.zero (Vec8U64.splat 0) (Vec8U64.splat 0) true
  else
    let numFull := (totalLen - 1) / 128
    let finalLen := totalLen - 128 * numFull
    let (hPre, tLoPre, tHiPre) := chain8 h0 0 0 0 numFull
    let (tLoF, tHiF) := addCounter tLoPre tHiPre finalLen.toUInt64
    let byteOff := 128 * numFull
    let finalBlk := Block8Way.pack
      (bytesBlock m0 byteOff) (bytesBlock m1 byteOff) (bytesBlock m2 byteOff) (bytesBlock m3 byteOff)
      (bytesBlock m4 byteOff) (bytesBlock m5 byteOff) (bytesBlock m6 byteOff) (bytesBlock m7 byteOff)
    compress8Way hPre finalBlk (Vec8U64.splat tLoF) (Vec8U64.splat tHiF) true
where
  chain8 (h : Digest8Way) (tLo tHi : UInt64) (blkIdx : Nat) :
      Nat → Digest8Way × UInt64 × UInt64
    | 0 => (h, tLo, tHi)
    | rem + 1 =>
      let (tLo', tHi') := addCounter tLo tHi 128
      let byteOff := 128 * blkIdx
      let blk := Block8Way.pack
        (bytesBlock m0 byteOff) (bytesBlock m1 byteOff)
        (bytesBlock m2 byteOff) (bytesBlock m3 byteOff)
        (bytesBlock m4 byteOff) (bytesBlock m5 byteOff)
        (bytesBlock m6 byteOff) (bytesBlock m7 byteOff)
      let h' := compress8Way h blk (Vec8U64.splat tLo') (Vec8U64.splat tHi') false
      chain8 h' tLo' tHi' (blkIdx + 1) rem

/-- Hash an array of equal-length leaf payloads `msgs` (every entry having byte
length `totalLen`) under `dom`, using 8-way vertical `BLAKE2b-512` batching. -/
def hashFixedLenArray (dom : Blake2bDomain) (totalLen : Nat) (msgs : Array ByteArray) :
    Array Digest64 :=
  let n := msgs.size
  let initDom := dom.initState
  let groups8 := n / 8
  let rem := n % 8
  let out := batchLoop initDom totalLen msgs groups8 0 (Array.mkEmpty n)
  tailLoop initDom msgs rem (groups8 * 8) out
where
  batchLoop (initDom : Digest64) (totalLen : Nat) (msgs : Array ByteArray) :
      Nat → Nat → Array Digest64 → Array Digest64
    | 0, _, out => out
    | k + 1, off, out =>
      let res := hashFixedLen8Way initDom totalLen
        (msgs.getD off ByteArray.empty) (msgs.getD (off + 1) ByteArray.empty)
        (msgs.getD (off + 2) ByteArray.empty) (msgs.getD (off + 3) ByteArray.empty)
        (msgs.getD (off + 4) ByteArray.empty) (msgs.getD (off + 5) ByteArray.empty)
        (msgs.getD (off + 6) ByteArray.empty) (msgs.getD (off + 7) ByteArray.empty)
      batchLoop initDom totalLen msgs k (off + 8) (pushDigest8Way out res)
  tailLoop (initDom : Digest64) (msgs : Array ByteArray) :
      Nat → Nat → Array Digest64 → Array Digest64
    | 0, _, out => out
    | k + 1, off, out =>
      let d := hashWithInit initDom (msgs.getD off ByteArray.empty)
      tailLoop initDom msgs k (off + 1) (out.push d)

/-! ## Protocol `v7-zk` 64-Byte Leaf Salts & `MerkleHasher` / `Mmcs` Instances -/

/-- A 64-byte `v7-zk` Merkle leaf salt (`V7_ZK_LEAF_SALT_BYTES = 64`), stored
unboxed as a `Digest64` (8 little-endian `UInt64` words). -/
structure Salt64 where
  data : Digest64
  deriving DecidableEq, Inhabited, Repr

namespace Salt64

/-- The 64 raw bytes of a `Salt64`. -/
@[inline] def toBytes (s : Salt64) : ByteArray := s.data.toBytes

/-- Decode a `Salt64` from exactly 64 bytes. -/
@[inline] def ofBytes? (bs : ByteArray) : Option Salt64 :=
  (Digest64.ofBytes? bs).map Salt64.mk

theorem toBytes_size (s : Salt64) : s.toBytes.size = 64 :=
  Digest64.toBytes_size s.data

/-- Append the 64 little-endian bytes of `s` to `bs`. -/
@[inline] def pushBytes (bs : ByteArray) (s : Salt64) : ByteArray :=
  pushDigest64 bs s.data

end Salt64

/-- RFC 7693 `personal` tag for keyed `v7-zk` leaf-salt derivation
(`"ix/v7zk/salt\0\0\0\0"`, matching `multi-stark/src/p3_adapter/v7_zk.rs`). -/
def v7ZkSaltPersonal : ByteArray := "ix/v7zk/salt".toUTF8

/-- RFC 7693 `personal` tag for deterministic public preprocessed salt seed
(`"ix/v7zk/prepsalt"`, matching `multi-stark/src/p3_adapter/v7_zk.rs`). -/
def v7ZkPrepSaltPersonal : ByteArray := "ix/v7zk/prepsalt".toUTF8

/-- Deterministic 32-byte salt seed for public preprocessed `v7-zk` commitments,
matching `v7_preprocessed_salt_seed()` in `multi-stark/src/p3_adapter/v7_zk.rs`. -/
def v7PreprocessedSaltSeed : ByteArray :=
  (hashWithPersonal v7ZkPrepSaltPersonal "preprocessed".toUTF8).toBytes.extract 0 32

/-- Derive a 64-byte leaf salt for `(height, rowIdx)` via keyed `BLAKE2b-512`
(`key = saltSeed32`, `personal = "ix/v7zk/salt\0\0\0\0"`, `height_u64_le || rowIdx_u64_le`),
matching `derive_v7_leaf_salt` in `multi-stark/src/p3_adapter/v7_zk.rs` bit-for-bit! -/
def deriveV7LeafSalt (saltSeed32 : ByteArray) (height rowIdx : Nat) : Salt64 :=
  let msg := pushU64LE (pushU64LE ByteArray.empty height.toUInt64) rowIdx.toUInt64
  ⟨hashKeyed saltSeed32 v7ZkSaltPersonal msg⟩

/-- Serialize a transparent base-field row (8 LE bytes per `Goldilocks`). -/
def baseRowBytes (row : Array Goldilocks) : ByteArray :=
  row.foldl Goldilocks.pushBytes (ByteArray.emptyWithCapacity (8 * row.size))

/-- Serialize a transparent `GoldilocksExt5` row (40 LE bytes per element). -/
def ext5RowBytes (row : Array GoldilocksExt5) : ByteArray :=
  row.foldl GoldilocksExt5.pushBytes (ByteArray.emptyWithCapacity (40 * row.size))

/-- Serialize a salted base-field row (`payload || salt_64B`, matching `hidingMmcs`). -/
def saltedBaseRowBytes (row : Array (Goldilocks ⊕ Salt64)) : ByteArray :=
  row.foldl (fun bs e =>
    match e with
    | .inl a => Goldilocks.pushBytes bs a
    | .inr s => Salt64.pushBytes bs s) ByteArray.empty

/-- Serialize a salted `GoldilocksExt5` row (`payload || salt_64B`, matching `hidingMmcs`). -/
def saltedExt5RowBytes (row : Array (GoldilocksExt5 ⊕ Salt64)) : ByteArray :=
  row.foldl (fun bs e =>
    match e with
    | .inl a => GoldilocksExt5.pushBytes bs a
    | .inr s => Salt64.pushBytes bs s) ByteArray.empty

/-- Transparent `v7` `MerkleHasher` over `Goldilocks` (`Blake2bDomain.v7MerkleLeaf` /
`v7MerkleCompress`). -/
def v7BaseHasher : MerkleHasher Goldilocks Digest64 where
  hashRows row := Blake2bDomain.v7MerkleLeaf.hashBytes (baseRowBytes row)
  compress a b := Blake2bDomain.v7MerkleCompress.compressPair a b

/-- Transparent `v7` `MerkleHasher` over `GoldilocksExt5`. -/
def v7Ext5Hasher : MerkleHasher GoldilocksExt5 Digest64 where
  hashRows row := Blake2bDomain.v7MerkleLeaf.hashBytes (ext5RowBytes row)
  compress a b := Blake2bDomain.v7MerkleCompress.compressPair a b

/-- Hiding `v7-zk` `MerkleHasher` over `Goldilocks ⊕ Salt64`
(`Blake2bDomain.v7ZkMerkleLeaf` / `v7ZkMerkleCompress`). -/
def v7ZkBaseHasher : MerkleHasher (Goldilocks ⊕ Salt64) Digest64 where
  hashRows row := Blake2bDomain.v7ZkMerkleLeaf.hashBytes (saltedBaseRowBytes row)
  compress a b := Blake2bDomain.v7ZkMerkleCompress.compressPair a b

/-- Hiding `v7-zk` `MerkleHasher` over `GoldilocksExt5 ⊕ Salt64`. -/
def v7ZkExt5Hasher : MerkleHasher (GoldilocksExt5 ⊕ Salt64) Digest64 where
  hashRows row := Blake2bDomain.v7ZkMerkleLeaf.hashBytes (saltedExt5RowBytes row)
  compress a b := Blake2bDomain.v7ZkMerkleCompress.compressPair a b

/-- Transparent `v7` input MMCS (reusing certified `Cryptix.CertiFRI.P3.prunedMmcs`). -/
def v7InputMmcs : Mmcs Goldilocks Digest64 := prunedMmcs v7BaseHasher

/-- Transparent `v7` FRI commit-phase MMCS (`GoldilocksExt5`, `Digest64`). -/
def v7FriMmcs : Mmcs GoldilocksExt5 Digest64 := prunedMmcs v7Ext5Hasher

/-- Hiding `v7-zk` input MMCS (reusing certified `hidingMmcs (prunedMmcs ...)`). -/
def v7ZkInputMmcs : Mmcs Goldilocks Digest64 := hidingMmcs (prunedMmcs v7ZkBaseHasher)

/-- Hiding `v7-zk` FRI commit-phase MMCS (`GoldilocksExt5`, `64 B` salts, `Digest64`). -/
def v7ZkFriMmcs : Mmcs GoldilocksExt5 Digest64 := hidingMmcs (prunedMmcs v7ZkExt5Hasher)

/-! ## 8-Way Multi-Matrix Merkle Tree Builder & Pruned / Hiding Proof Opener -/

/-- A committed matrix stored as raw little-endian bytes per row, so one tree
builder serves both base-field (`Goldilocks`) and extension-field (`GoldilocksExt5`)
matrices with zero duplication. -/
structure RawByteMatrix where
  /-- Logical column count (in field elements, for `Dimensions`). -/
  width : Nat
  /-- Log of row count (`2^logHeight` rows). -/
  logHeight : Nat
  /-- Byte width of a single row (`8 * width` for `Goldilocks`, `40 * width` for `Ext5`). -/
  rowByteLen : Nat
  /-- Row `r` serialized as `rowByteLen` little-endian bytes. -/
  rowBytes : Nat → ByteArray

/-- A built 8-way `BLAKE2b-512` Merkle tree (cap height `0`, single `Digest64` root). -/
structure MerkleTree8Way where
  /-- Dimensions of all committed matrices in batch order. -/
  dims : Array Dimensions
  /-- Depth of the tree (`maxLogHeight dims`). -/
  topLogHeight : Nat
  /-- Leaf domain (`v7MerkleLeaf` or `v7ZkMerkleLeaf`). -/
  leafDomain : Blake2bDomain
  /-- Internal compression domain (`v7MerkleCompress` or `v7ZkMerkleCompress`). -/
  compressDomain : Blake2bDomain
  /-- Optional 32-byte salt seed (`some seed` for `v7-zk`, `none` for transparent `v7`). -/
  saltSeed : Option ByteArray
  /-- Digest layers from leaf layer (`layers[0]`, size `2^topLogHeight`) up to
  root layer (`layers[topLogHeight]`, size `1`). -/
  layers : Array (Array Digest64)
  /-- Root commitment digest (`layers[topLogHeight][0]`). -/
  root : Digest64

/-- Concatenate row `r` of every matrix in `mats` having `logHeight == targetH`
(in batch order), appending `deriveV7LeafSalt seed (2^targetH) r` if `saltSeed = some seed`. -/
private def buildGroupPayload (mats : Array RawByteMatrix) (targetH r : Nat)
    (saltSeed : Option ByteArray) (totalBytes : Nat) : ByteArray :=
  let base := go mats targetH r mats.size 0 (ByteArray.emptyWithCapacity totalBytes)
  match saltSeed with
  | none => base
  | some seed => Salt64.pushBytes base (deriveV7LeafSalt seed (1 <<< targetH) r)
where
  go (mats : Array RawByteMatrix) (targetH r : Nat) : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, mIdx, acc =>
      match mats[mIdx]? with
      | some m =>
        let acc' := if m.logHeight == targetH then acc ++ m.rowBytes r else acc
        go mats targetH r rem (mIdx + 1) acc'
      | none => go mats targetH r rem (mIdx + 1) acc

/-- Total byte length of one height-group leaf payload at `targetH`. -/
private def groupPayloadLen (mats : Array RawByteMatrix) (targetH : Nat)
    (saltSeed : Option ByteArray) : Nat :=
  let payload := mats.foldl (fun acc m => if m.logHeight == targetH then acc + m.rowByteLen else acc) 0
  match saltSeed with
  | none => payload
  | some _ => payload + 64

/-- Whether any matrix in `mats` has `logHeight == targetH`. -/
private def matsHaveHeight (mats : Array RawByteMatrix) (targetH : Nat) : Bool :=
  mats.any (fun m => m.logHeight == targetH)

/-- Hash all `2^targetH` leaves of height group `targetH` using 8-way `BLAKE2b-512`. -/
private def hashHeightGroupLayer (dom : Blake2bDomain) (mats : Array RawByteMatrix)
    (targetH : Nat) (saltSeed : Option ByteArray) : Array Digest64 :=
  let numRows := 1 <<< targetH
  let totalLen := groupPayloadLen mats targetH saltSeed
  let payloads := buildAll mats targetH saltSeed totalLen numRows 0 (Array.mkEmpty numRows)
  hashFixedLenArray dom totalLen payloads
where
  buildAll (mats : Array RawByteMatrix) (targetH : Nat) (saltSeed : Option ByteArray)
      (totalLen : Nat) : Nat → Nat → Array ByteArray → Array ByteArray
    | 0, _, out => out
    | rem + 1, r, out =>
      let p := buildGroupPayload mats targetH r saltSeed totalLen
      buildAll mats targetH saltSeed totalLen rem (r + 1) (out.push p)

/-- **Build an 8-way batched `BLAKE2b-512` Merkle tree** over multi-height matrices
`mats`, matching `Cryptix.CertiFRI.Merkle` layout exactly (injecting shorter
matrices at their matching height layer via `compress(parent, hashRows(group))`). -/
def buildMerkleTree8Way (leafDom compressDom : Blake2bDomain)
    (saltSeed : Option ByteArray) (mats : Array RawByteMatrix) : MerkleTree8Way :=
  let dims : Array Dimensions := mats.map fun m => { width := m.width, logHeight := m.logHeight }
  let top := Merkle.maxLogHeight dims.toList
  let leafLayer := hashHeightGroupLayer leafDom mats top saltSeed
  let layers := buildUp leafDom compressDom saltSeed mats top top leafLayer #[leafLayer]
  let root := (layers.getD top #[]).getD 0 default
  { dims
    topLogHeight := top
    leafDomain := leafDom
    compressDomain := compressDom
    saltSeed
    layers
    root }
where
  buildUp (leafDom compressDom : Blake2bDomain) (saltSeed : Option ByteArray)
      (mats : Array RawByteMatrix) (top : Nat) :
      Nat → Array Digest64 → Array (Array Digest64) → Array (Array Digest64)
    | 0, _, acc => acc
    | rem + 1, prev, acc =>
      let nextH := rem
      let combined := compressLayerPairs compressDom prev
      let nextLayer :=
        if matsHaveHeight mats nextH then
          let injected := hashHeightGroupLayer leafDom mats nextH saltSeed
          compressTwoArrays compressDom combined injected
        else
          combined
      buildUp leafDom compressDom saltSeed mats top rem nextLayer (acc.push nextLayer)

/-- Sort and deduplicate a list of natural numbers in ascending order. -/
def sortDedupAsc (xs : List Nat) : List Nat :=
  (xs.mergeSort fun a b => a ≤ b).eraseRepsBy (· == ·)

/-- Compute a single-query full Merkle path (leaf level first, length `topLogHeight`). -/
def MerkleTree8Way.openSinglePath (tree : MerkleTree8Way) (index : Nat) : List Digest64 :=
  go tree.layers tree.topLogHeight 0 index []
where
  go (layers : Array (Array Digest64)) : Nat → Nat → Nat → List Digest64 → List Digest64
    | 0, _, _, acc => acc.reverse
    | rem + 1, level, idx, acc =>
      let sib := (layers.getD level #[]).getD (idx ^^^ 1) default
      go layers rem (level + 1) (idx >>> 1) (sib :: acc)

/-- Compute Plonky3's pruned multi-opening proof (`PrunedPaths Digest64`) for
queried `indices`, matching `Cryptix.CertiFRI.P3.restorePaths` bit-for-bit! -/
def MerkleTree8Way.openMultiPruned (tree : MerkleTree8Way) (indices : Array Nat) :
    PrunedPaths Digest64 :=
  if indices.isEmpty then
    { siblingHashes := #[] }
  else
    let frontier := sortDedupAsc indices.toList
    let sibs := ascendLevels tree.layers tree.topLogHeight 0 frontier #[]
    { siblingHashes := sibs }
where
  walkFrontier (layer : Array Digest64) :
      Nat → List Nat → List Nat → Array Digest64 → List Nat × Array Digest64
    | 0, _, nextRev, sibs => (nextRev.reverse, sibs)
    | _, [], nextRev, sibs => (nextRev.reverse, sibs)
    | fuel + 1, idx :: rest, nextRev, sibs =>
      match rest with
      | next :: rest' =>
        if idx / 2 == next / 2 then
          walkFrontier layer fuel rest' (idx / 2 :: nextRev) sibs
        else
          let sib := layer.getD (idx ^^^ 1) default
          walkFrontier layer fuel rest (idx / 2 :: nextRev) (sibs.push sib)
      | [] =>
        let sib := layer.getD (idx ^^^ 1) default
        ((idx / 2 :: nextRev).reverse, sibs.push sib)
  ascendLevels (layers : Array (Array Digest64)) :
      Nat → Nat → List Nat → Array Digest64 → Array Digest64
    | 0, _, _, sibs => sibs
    | rem + 1, level, frontier, sibs =>
      let layer := layers.getD level #[]
      let (nextFrontier, sibs') := walkFrontier layer frontier.length frontier [] sibs
      ascendLevels layers rem (level + 1) nextFrontier sibs'

/-- Compute the hiding multi-opening proof (`HidingMultiProof Salt64 (PrunedPaths Digest64)`)
for queried `indices`, matching `Cryptix.CertiFRI.Stark.hidingMmcs` bit-for-bit! -/
def MerkleTree8Way.openMultiHiding (tree : MerkleTree8Way) (indices : Array Nat) :
    HidingMultiProof Salt64 (PrunedPaths Digest64) :=
  let pruned := tree.openMultiPruned indices
  if indices.isEmpty then
    { salts := #[], pruned }
  else
    let seed := tree.saltSeed.getD ByteArray.empty
    let groups := saltGroups tree.dims.toList
    let salts : Array (Array Salt64) := (groups.map fun h =>
      let nodes := saltNodes (tree.topLogHeight - h) indices
      (nodes.map fun nodeIdx => deriveV7LeafSalt seed (1 <<< h) nodeIdx).toArray).toArray
    { salts, pruned }

/-! ## High-Level Builders & Verification Helpers Against `Cryptix.CertiFRI.P3` MMCS -/

/-- Build a transparent `v7` Merkle tree over base-field matrices (`Array (Array (Array Goldilocks))`). -/
def buildBaseTreeTransparent (dims : Array Dimensions)
    (rowsAt : Array (Nat → Array Goldilocks)) : MerkleTree8Way :=
  let mats : Array RawByteMatrix := Array.ofFn (n := dims.size) fun i =>
    let d := dims[i]
    let f := rowsAt.getD i.val (fun _ => #[])
    { width := d.width
      logHeight := d.logHeight
      rowByteLen := 8 * d.width
      rowBytes := fun r => baseRowBytes (f r) }
  buildMerkleTree8Way .v7MerkleLeaf .v7MerkleCompress none mats

/-- Build a hiding `v7-zk` (`64 B` salted) Merkle tree over base-field matrices. -/
def buildBaseTreeZk (saltSeed32 : ByteArray) (dims : Array Dimensions)
    (rowsAt : Array (Nat → Array Goldilocks)) : MerkleTree8Way :=
  let mats : Array RawByteMatrix := Array.ofFn (n := dims.size) fun i =>
    let d := dims[i]
    let f := rowsAt.getD i.val (fun _ => #[])
    { width := d.width
      logHeight := d.logHeight
      rowByteLen := 8 * d.width
      rowBytes := fun r => baseRowBytes (f r) }
  buildMerkleTree8Way .v7ZkMerkleLeaf .v7ZkMerkleCompress (some saltSeed32) mats

/-- Build a transparent `v7` Merkle tree over `GoldilocksExt5` matrices. -/
def buildExt5TreeTransparent (dims : Array Dimensions)
    (rowsAt : Array (Nat → Array GoldilocksExt5)) : MerkleTree8Way :=
  let mats : Array RawByteMatrix := Array.ofFn (n := dims.size) fun i =>
    let d := dims[i]
    let f := rowsAt.getD i.val (fun _ => #[])
    { width := d.width
      logHeight := d.logHeight
      rowByteLen := 40 * d.width
      rowBytes := fun r => ext5RowBytes (f r) }
  buildMerkleTree8Way .v7MerkleLeaf .v7MerkleCompress none mats

/-- Build a hiding `v7-zk` (`64 B` salted) Merkle tree over `GoldilocksExt5` matrices. -/
def buildExt5TreeZk (saltSeed32 : ByteArray) (dims : Array Dimensions)
    (rowsAt : Array (Nat → Array GoldilocksExt5)) : MerkleTree8Way :=
  let mats : Array RawByteMatrix := Array.ofFn (n := dims.size) fun i =>
    let d := dims[i]
    let f := rowsAt.getD i.val (fun _ => #[])
    { width := d.width
      logHeight := d.logHeight
      rowByteLen := 40 * d.width
      rowBytes := fun r => ext5RowBytes (f r) }
  buildMerkleTree8Way .v7ZkMerkleLeaf .v7ZkMerkleCompress (some saltSeed32) mats

/-- Verify a transparent `v7` base-field multi-opening under `Cryptix.CertiFRI.P3.prunedMmcs`. -/
def verifyBaseTransparent (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (openedRows : Array (Array (Array Goldilocks))) (proof : PrunedPaths Digest64) : Bool :=
  v7InputMmcs.verifyMultiBatch root dims indices openedRows proof

/-- Verify a hiding `v7-zk` base-field multi-opening under `Cryptix.CertiFRI.Stark.hidingMmcs`. -/
def verifyBaseZk (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (openedRows : Array (Array (Array Goldilocks)))
    (proof : HidingMultiProof Salt64 (PrunedPaths Digest64)) : Bool :=
  v7ZkInputMmcs.verifyMultiBatch root dims indices openedRows proof

/-- Verify a transparent `v7` `GoldilocksExt5` multi-opening under `Cryptix.CertiFRI.P3.prunedMmcs`. -/
def verifyExt5Transparent (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (openedRows : Array (Array (Array GoldilocksExt5))) (proof : PrunedPaths Digest64) : Bool :=
  v7FriMmcs.verifyMultiBatch root dims indices openedRows proof

/-- Verify a hiding `v7-zk` `GoldilocksExt5` multi-opening under `Cryptix.CertiFRI.Stark.hidingMmcs`. -/
def verifyExt5Zk (root : Digest64) (dims : Array Dimensions) (indices : Array Nat)
    (openedRows : Array (Array (Array GoldilocksExt5)))
    (proof : HidingMultiProof Salt64 (PrunedPaths Digest64)) : Bool :=
  v7ZkFriMmcs.verifyMultiBatch root dims indices openedRows proof

end Cryptix.Merkle.Blake2b8Way
