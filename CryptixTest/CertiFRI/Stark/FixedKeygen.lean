import CryptixTest.CertiFRI.Stark.V6Bytes
import Cryptix.CertiFRI.P3.FixedKeygen

/-!
# The commitment to the fixed traces of a multi-stark key

`CryptixTest/CertiFRI/vectors/stark/v6-bytes/pinned_three_shard/fixed_trace.bin` holds the fixed traces
of the `pinned_three_shard` key, written by multi-stark from the system it builds
(`multi-stark/tests/fixed_trace_fixture.rs`), which also checks that the key's commitment root is
the one in `system.bin`. The file is little-endian `u64` words: the number of circuits, then for
each circuit the number of rows and of columns of its fixed trace (both `0` without one) and its
entries, row by row.

The test recomputes the commitment from these traces with `FixedKeygen.fixedRoot`, the executable
key generator the proofs package identifies with the commitment of the soundness theorems for
generated keys (`Proofs/CryptixProofs/CertiFRI/P3/FixedKeygenEq.lean`), and compares it with the root the
key carries. A trace changed in one entry gives another root.

The same test file of multi-stark writes `fixed-keygen/synthetic_root.bin`, the root of two
synthetic fixed traces of `2 ^ 10 × 3` and `2 ^ 8 × 2` pseudo-random entries (`syntheticEntry`);
`fixedRoot` recomputes it from the same entries. On small traces, the rows of the transform
(`fixedMatrix`), of the barycentric extension (`baryMatrix`) and of the entrywise Lagrange formula
(`lagrangeMatrix`) are compared.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.FixedKeygen

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen
open CryptixTest.CertiFRI.Stark.V6Bytes

/-! ## Reading the fixed traces -/

/-- The little-endian `u64` word at byte `i`. -/
def u64At (b : ByteArray) (i : Nat) : Nat :=
  (List.range 8).foldr (fun k acc => acc * 256 + (b.get! (i + k)).toNat) 0

/-- The fixed traces of `k` circuits from byte `pos` on, appended to `acc`; none unless they end
exactly at the end of `b` with every entry a canonical representative. -/
def readCircuits (b : ByteArray) : Nat → Nat → FixedTrace Goldilocks → Option (FixedTrace Goldilocks)
  | 0, pos, acc => if pos = b.size then some acc else none
  | k + 1, pos, acc =>
    let h := u64At b pos
    let w := u64At b (pos + 8)
    let next := pos + 16 + 8 * (h * w)
    if next ≤ b.size then
      let rows : Array (Array Goldilocks) := Array.ofFn (n := h) fun r =>
        Array.ofFn (n := w) fun c => Goldilocks.ofNat (u64At b (pos + 16 + 8 * (r * w + c)))
      let canonical := (List.range (h * w)).all fun i =>
        decide (u64At b (pos + 16 + 8 * i) < Goldilocks.order)
      if canonical then readCircuits b k next (acc.push rows) else none
    else none

/-- The fixed traces a `fixed_trace.bin` file holds. -/
def parseFixedTrace (b : ByteArray) : Option (FixedTrace Goldilocks) :=
  if 8 ≤ b.size then readCircuits b (u64At b 0) 8 #[] else none

/-! ## The `pinned_three_shard` key -/

/-- The bytes of `pinned_three_shard/fixed_trace.bin`. -/
def pinnedThreeShardFixedTraceBytes : ByteArray :=
  include_bytes "../vectors/stark/v6-bytes/pinned_three_shard/fixed_trace.bin"

/-- **The fixed traces of the `pinned_three_shard` key**: none for circuit `0`, the table
`(i, i²)` of four rows for circuit `1`. -/
def pinnedThreeShardFixedTrace : FixedTrace Goldilocks :=
  (parseFixedTrace pinnedThreeShardFixedTraceBytes).getD #[]

/-- The `pinned_three_shard` key. -/
def pinnedThreeShardKey : Option Key := decodeKey pinnedThreeShard.system

/-- The pinned system of the `pinned_three_shard` key. -/
def pinnedThreeShardSystem : Option (System Goldilocks Digest) :=
  pinnedThreeShardKey.bind Key.toPinnedSystem

#guard (parseFixedTrace pinnedThreeShardFixedTraceBytes).isSome
#guard pinnedThreeShardFixedTrace ==
  #[#[], #[#[1, 1], #[2, 4], #[3, 9], #[4, 16]].map (·.map Goldilocks.ofNat)]
#guard pinnedThreeShardSystem.map (·.preprocessedIndices) == some #[none, some 0]
#guard pinnedThreeShardSystem.map (fun sys => sys.fri.logBlowup) == some 2

/-- The root `FixedKeygen.fixedRoot` computes for the fixed traces `T` of the
`pinned_three_shard` system. -/
def rootOf (T : FixedTrace Goldilocks) : Option Digest :=
  pinnedThreeShardSystem.map fun sys => fixedRoot sys T

-- The generated root is the root the key carries.
#guard (pinnedThreeShardKey.bind (·.preprocessedCommit)) ==
  (rootOf pinnedThreeShardFixedTrace).map (#[·])

/-- The fixed traces with entry `(r, c)` of circuit `1` increased by one. -/
def perturbed (r c : Nat) : FixedTrace Goldilocks :=
  pinnedThreeShardFixedTrace.modify 1 fun rows => rows.modify r fun row => row.modify c (· + 1)

#guard rootOf (perturbed 0 0) != rootOf pinnedThreeShardFixedTrace
#guard rootOf (perturbed 3 1) != rootOf pinnedThreeShardFixedTrace

/-! ## A synthetic key of two fixed tables -/

/-- Entry `(r, c)` of the fixed trace of circuit `ci` of the synthetic key: a word wrapping in
64 bits, reduced modulo the order (`synthetic_entry` of `multi-stark/tests/fixed_trace_fixture.rs`).
-/
def syntheticEntry (ci r c : Nat) : Goldilocks :=
  let w : UInt64 := r.toUInt64 * 0x9e3779b97f4a7c15 + c.toUInt64 * 0xc2b2ae3d27d4eb4f +
    ci.toUInt64 * 0xd6e8feb86659fd93 + r.toUInt64 * r.toUInt64
  Goldilocks.ofNat w.toNat

/-- Fixed traces of synthetic entries, of the given numbers of rows and columns. -/
def syntheticTrace (shapes : Array (Nat × Nat)) : FixedTrace Goldilocks :=
  shapes.mapIdx fun ci (h, w) =>
    Array.ofFn (n := h) fun r => Array.ofFn (n := w) fun c => syntheticEntry ci r c

/-- The `pinned_three_shard` system (blowup `4`) with circuits of fixed traces of the given
shapes, each under the commitment. -/
def syntheticSystem (shapes : Array (Nat × Nat)) : Option (System Goldilocks Digest) :=
  pinnedThreeShardSystem.map fun sys =>
    { sys with
      circuits := shapes.map fun (h, w) =>
        { (default : Circuit Goldilocks) with preprocessedWidth := w, preprocessedHeight := h }
      preprocessedIndices := Array.ofFn (n := shapes.size) fun i => some i.val }

/-- The shapes of the synthetic key of `multi-stark/tests/fixed_trace_fixture.rs`: two matrices
of different heights under one commitment. -/
def syntheticShapes : Array (Nat × Nat) := #[(1024, 3), (256, 2)]

/-- The root multi-stark commits the synthetic fixed traces to. -/
def syntheticRootBytes : ByteArray :=
  include_bytes "../vectors/stark/fixed-keygen/synthetic_root.bin"

-- The generated root of `2 ^ 10` and `2 ^ 8` rows is multi-stark's.
#guard (syntheticSystem syntheticShapes).map (fixedRoot · (syntheticTrace syntheticShapes)) ==
  Digest.ofBytes? syntheticRootBytes
-- A trace changed in one entry gives another root.
#guard (syntheticSystem syntheticShapes).map (fixedRoot · ((syntheticTrace syntheticShapes).modify
    0 fun rows => rows.modify 1000 fun row => row.modify 2 (· + 1))) !=
  Digest.ofBytes? syntheticRootBytes

/-! ## The three extensions agree -/

/-- The rows of the extension of circuit `ci` of the synthetic traces of `shapes` at blowup `4`,
by `fixedMatrix`, `baryMatrix` and `lagrangeMatrix`. -/
def extensionRows (shapes : Array (Nat × Nat)) (ci : Nat) :
    List (Array Goldilocks) × List (Array Goldilocks) × List (Array Goldilocks) :=
  let T := syntheticTrace shapes
  let w := (shapes.getD ci (0, 0)).2
  let rows (m : RowsMatrix Goldilocks) := (List.range (2 ^ m.logHeight)).map m.row
  (rows (fixedMatrix 2 T ci w), rows (baryMatrix 2 T ci w), rows (lagrangeMatrix 2 T ci w))

#guard (List.range 2).all fun ci =>
  let (fast, bary, lagrange) := extensionRows #[(16, 2), (8, 3)] ci
  fast == lagrange && bary == lagrange
#guard (List.range 2).all fun ci =>
  let (fast, bary, lagrange) := extensionRows #[(1, 2), (2, 1)] ci
  fast == lagrange && bary == lagrange

end CryptixTest.CertiFRI.Stark.FixedKeygen
