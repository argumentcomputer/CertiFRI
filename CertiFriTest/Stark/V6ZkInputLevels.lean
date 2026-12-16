import CertiFriP3.ZkInputLevels
import CertiFriTest.Stark.V6ZkSingle

/-!
# The check of the levels of the batches other than the fixed batch on the hiding fixtures

`inAtLayersB` (`CertiFriP3/ZkInputLevels.lean`) on the keys and proofs of the three-circuit
hiding fixtures. Nothing is proved here.
-/

namespace CertiFriTest.Stark.V6ZkInputLevels

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.P3.ZkInputLevels
open CertiFriTest.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

/-- `inAtLayersB` on a fixture, if its key and proof decode. -/
def inLayersOk (f : Fixture) : Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => inAtLayersB sys p.active p.logDegrees
    | none => false
  | _, _ => false

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all inLayersOk

end CertiFriTest.Stark.V6ZkInputLevels
