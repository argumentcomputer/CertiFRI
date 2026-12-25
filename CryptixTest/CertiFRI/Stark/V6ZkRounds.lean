import Cryptix.CertiFRI.P3.ZkConcreteChecks
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# Folding rounds against roll-in layers on the hiding fixtures

The folding schedule `sched` and the layers `layers` of the three hiding single-proof fixtures,
read from the key and the proof bytes. The concrete zero-knowledge model has one folding round
per layer past the first (`rOf pk = |layers| - 1`); every fixture has more rounds:

| fixture                  | schedule                   | layers      | rounds | `rOf` |
|--------------------------|----------------------------|-------------|--------|-------|
| `three_circuit`          | `[1, 1, 1, 1, 1, 1, 1, 1]` | `[7, 6, 5]` | 8      | 2     |
| `three_circuit_8ary`     | `[1, 1, 3, 3]`             | `[9, 8, 7]` | 4      | 2     |
| `ultra_compact_400kb_zk` | `[1, 2]`                   | `[10, 9]`   | 2      | 1     |

`sched` and `layers` are definitionally `pubSchedule` and `pubLayers` (`sched_eq`, `layers_eq` in
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofZkKeyOkB.lean`), and these values are the hypotheses of
`not_friGoodAt_threeCircuit` and its siblings in
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofStreamRounds.lean`. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkRounds

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

/-- The schedule, the layers, the log height of the first domain, the log final height and the
largest log arity of a fixture. -/
def info (f : Fixture) : Option (List Nat × List Nat × Nat × Nat × Nat) :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    k.toSystem.map fun sys =>
      (sched sys p.active p.logDegrees, layers p.active p.logDegrees,
        logMax sys p.active p.logDegrees, sys.fri.logFinalHeight, sys.fri.maxLogArity)
  | _, _ => none

/-- The number of folding rounds and the number of layers past the first. -/
def roundsVsLayers (f : Fixture) : Option (Nat × Nat) :=
  (info f).map fun (s, l, _) => (s.length, l.length - 1)

#guard info threeCircuit = some ([1, 1, 1, 1, 1, 1, 1, 1], [7, 6, 5], 10, 2, 1)
#guard info threeCircuit8ary = some ([1, 1, 3, 3], [9, 8, 7], 12, 4, 3)
#guard info ultraCompact = some ([1, 2], [10, 9], 15, 12, 3)

#guard roundsVsLayers threeCircuit = some (8, 2)
#guard roundsVsLayers threeCircuit8ary = some (4, 2)
#guard roundsVsLayers ultraCompact = some (2, 1)

end CryptixTest.CertiFRI.Stark.V6ZkRounds
