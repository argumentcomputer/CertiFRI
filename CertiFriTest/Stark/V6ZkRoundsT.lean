import CertiFriP3.ZkConcreteChecks
import CertiFriTest.Stark.V6ZkSingle

/-!
# The conditions of the truncated-rounds model on the hiding fixtures

`nizk_hidingSingle_concreteT` (`Proofs/CertiFriProofs/Exec/Zk/WholeProofStreamKeyT.lean`) truncates
the folding rounds at the last roll-in. It needs `rOf pk ≤ |pubSchedule|`, and its model rolls
layer `h` in at round `h`: layer `h` sits on the level `cumLogArity sched h` of the first domain,
for every layer, in order. `roundsOk` checks both, from the key and the proof bytes; it holds on
the three hiding fixtures. A key whose layer heights skip a fold level fails `layersAtRounds`.
Nothing is proved here.
-/

namespace CertiFriTest.Stark.V6ZkRoundsT

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.P3.ZkConcreteChecks
open CertiFriTest.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- At least as many folding rounds as layers past the first. -/
def roundsLe : Bool :=
  decide ((layers active ld).length - 1 ≤ (sched sys active ld).length)

/-- Layer `h` sits on the level reached after the first `h` rounds, for every layer. -/
def layersAtRounds : Bool :=
  (List.range (layers active ld).length).all fun h =>
    lvlAt sys active ld h == cumLogArity (sched sys active ld) h

/-- Both conditions on a fixture, if its key and proof decode. -/
def roundsOk (f : Fixture) : Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => roundsLe sys p.active p.logDegrees && layersAtRounds sys p.active p.logDegrees
    | none => false
  | _, _ => false

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all roundsOk

end CertiFriTest.Stark.V6ZkRoundsT
