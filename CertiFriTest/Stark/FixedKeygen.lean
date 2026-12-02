import CertiFriTest.Stark.V6Bytes
import CertiFriP3.FixedKeygen

/-!
# The commitment to the fixed traces of a multi-stark key

`CertiFriTest/vectors/stark/v6-bytes/pinned_three_shard/fixed_trace.bin` holds the fixed traces
of the `pinned_three_shard` key, written by multi-stark from the system it builds
(`multi-stark/tests/fixed_trace_fixture.rs`), which also checks that the key's commitment root is
the one in `system.bin`. The file is little-endian `u64` words: the number of circuits, then for
each circuit the number of rows and of columns of its fixed trace (both `0` without one) and its
entries, row by row.

The test recomputes the commitment from these traces with `FixedKeygen.fixedRoot`, the executable
key generator the proofs package identifies with the commitment of the soundness theorems for
generated keys (`Proofs/CertiFriProofs/P3/FixedKeygenEq.lean`), and compares it with the root the
key carries. A trace changed in one entry gives another root.

This is a test on one key. Nothing is proved here.
-/

namespace CertiFriTest.Stark.FixedKeygen

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.FixedKeygen
open CertiFriTest.Stark.V6Bytes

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

end CertiFriTest.Stark.FixedKeygen
