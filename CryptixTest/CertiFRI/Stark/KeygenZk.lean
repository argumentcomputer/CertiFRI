import Cryptix.CertiFRI.P3.KeygenZk
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The commitment of a hiding key to its fixed traces

The `three_circuit`, `three_circuit_8ary` and `ultra_compact_400kb_zk` hiding single-proof
fixtures (`CryptixTest/CertiFRI/vectors/stark/v6-zk-single`, written by
`multi-stark/tests/v6_zk_single_fixtures.rs`) have three circuits; circuit `1` is the fixed table
of `n` rows `(i, i²)`, `i = 1, …, n` (`n = 32`, `128` and `512`), and the others have no fixed
trace. The test recomputes the commitment of each key to its table with `KeygenZk.keygenZk` (the
salted tree of the low-degree extensions at twice the height of the trace, with the public salts
of `v6-zk`) and compares it with the commitment `system.bin` carries. A table changed in one entry
gives another commitment.

This is a test on three keys. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.KeygenZk

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen
  Cryptix.CertiFRI.P3.KeygenZk

/-- The fixed traces of the three-circuit keys: none for circuits `0` and `2`, the table
`(i, i²)` of `n` rows for circuit `1`. -/
def tableTrace (n : Nat) : FixedTrace Goldilocks :=
  #[#[], (Array.range n).map (fun r => #[Goldilocks.ofNat (r + 1), Goldilocks.ofNat ((r + 1) ^ 2)]),
    #[]]

/-- The hiding key of a fixture. -/
def keyOf (f : V6ZkSingle.Fixture) : Option ZkKey := decodeZkKey f.system

/-- The hiding system of the key of a fixture. -/
def systemOf (f : V6ZkSingle.Fixture) : Option (System Goldilocks Digest) :=
  (keyOf f).bind ZkKey.toSystem

/-- The commitment `KeygenZk.keygenZk` puts in the key of a fixture for the fixed traces `T`. -/
def commitOf (f : V6ZkSingle.Fixture) (T : FixedTrace Goldilocks) : Option (Option (Array Digest)) :=
  (keyOf f).bind fun k => (systemOf f).map fun sys => (keygenZk k sys T).key.preprocessedCommit

/-- The generated commitment is the commitment the key of the fixture carries. -/
def keygenMatches (f : V6ZkSingle.Fixture) (T : FixedTrace Goldilocks) : Bool :=
  (keyOf f).isSome && commitOf f T == (keyOf f).map (·.key.preprocessedCommit)

/-- The fixed traces with entry `(r, c)` of circuit `1` increased by one. -/
def perturbed (T : FixedTrace Goldilocks) (r c : Nat) : FixedTrace Goldilocks :=
  T.modify 1 fun rows => rows.modify r fun row => row.modify c (· + 1)

#guard (systemOf V6ZkSingle.threeCircuit).map (·.preprocessedIndices) ==
  some #[none, some 0, none]
#guard (systemOf V6ZkSingle.threeCircuit).map (fun sys => sys.fri.logBlowup) == some 2

-- The generated commitments are the commitments the keys carry.
#guard keygenMatches V6ZkSingle.threeCircuit (tableTrace 32)
#guard keygenMatches V6ZkSingle.threeCircuit8ary (tableTrace 128)
#guard keygenMatches V6ZkSingle.ultraCompact (tableTrace 512)

-- A table changed in one entry gives another commitment.
#guard !keygenMatches V6ZkSingle.threeCircuit (perturbed (tableTrace 32) 0 0)
#guard !keygenMatches V6ZkSingle.threeCircuit (perturbed (tableTrace 32) 31 1)
#guard !keygenMatches V6ZkSingle.ultraCompact (perturbed (tableTrace 512) 511 1)

end CryptixTest.CertiFRI.Stark.KeygenZk
