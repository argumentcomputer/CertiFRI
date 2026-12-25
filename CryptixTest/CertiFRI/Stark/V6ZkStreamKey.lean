import Cryptix.CertiFRI.P3.ZkStreamChecks
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The conditions on the FRI query structure on the hiding fixtures

`streamKeyBytes` (`Cryptix/CertiFRI/P3/ZkStreamChecks.lean`) holds on the `three_circuit`,
`three_circuit_8ary` and `ultra_compact_400kb_zk` fixtures: at least two queries, the floor at
every layer with the first log arity, and the degree of every roll-in at the first layer.
Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkStreamKey

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  streamKeyBytes f.system f.proof

/-- The three conditions on a fixture, separately, if its key and proof decode. -/
def parts (f : Fixture) : List Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      [decide (2 ≤ sys.fri.numQueries), floorB sys p.active p.logDegrees,
        rollDegB sys p.active p.logDegrees]
    | none => []
  | _, _ => []

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f => parts f == [true, true, true]

end CryptixTest.CertiFRI.Stark.V6ZkStreamKey
