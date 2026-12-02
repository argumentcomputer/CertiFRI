import CertiFriP3.KeygenZk
import CertiFriTest.Stark.V6ZkSingle

/-!
# The commitment of a hiding key to its fixed traces

The `three_circuit` hiding single-proof fixture (`CertiFriTest/vectors/stark/v6-zk-single`,
written by `multi-stark/tests/v6_zk_single_fixtures.rs`) has three circuits; circuit `1` is the
fixed table of `32` rows `(i, i²)`, `i = 1, …, 32`, and the others have no fixed trace. The test
recomputes the commitment of the key to that table with `KeygenZk.keygenZk` (the salted tree of
the low-degree extensions at twice the height of the trace, with the public salts of `v6-zk`) and
compares it with the commitment `system.bin` carries. A table changed in one entry gives another
commitment.

This is a test on one key. Nothing is proved here.
-/

namespace CertiFriTest.Stark.KeygenZk

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.FixedKeygen
  CertiFri.P3.KeygenZk

/-- The fixed traces of the `three_circuit` key: none for circuits `0` and `2`, the table
`(i, i²)` of `32` rows for circuit `1`. -/
def threeCircuitFixedTrace : FixedTrace Goldilocks :=
  #[#[], (Array.range 32).map (fun r => #[Goldilocks.ofNat (r + 1), Goldilocks.ofNat ((r + 1) ^ 2)]),
    #[]]

/-- The `three_circuit` hiding key. -/
def threeCircuitKey : Option ZkKey := decodeZkKey V6ZkSingle.threeCircuit.system

/-- The hiding system of the `three_circuit` key. -/
def threeCircuitSystem : Option (System Goldilocks Digest) :=
  threeCircuitKey.bind ZkKey.toSystem

#guard threeCircuitKey.isSome
#guard threeCircuitSystem.map (·.preprocessedIndices) == some #[none, some 0, none]
#guard threeCircuitSystem.map (fun sys => sys.fri.logBlowup) == some 2

/-- The commitment `KeygenZk.keygenZk` puts in the `three_circuit` key for the fixed traces
`T`. -/
def commitOf (T : FixedTrace Goldilocks) : Option (Option (Array Digest)) :=
  threeCircuitKey.bind fun k => threeCircuitSystem.map fun sys =>
    (keygenZk k sys T).key.preprocessedCommit

-- The generated commitment is the commitment the key carries.
#guard commitOf threeCircuitFixedTrace ==
  threeCircuitKey.map (·.key.preprocessedCommit)

/-- The fixed traces with entry `(r, c)` of circuit `1` increased by one. -/
def perturbed (r c : Nat) : FixedTrace Goldilocks :=
  threeCircuitFixedTrace.modify 1 fun rows => rows.modify r fun row => row.modify c (· + 1)

#guard commitOf (perturbed 0 0) != commitOf threeCircuitFixedTrace
#guard commitOf (perturbed 31 1) != commitOf threeCircuitFixedTrace

end CertiFriTest.Stark.KeygenZk
