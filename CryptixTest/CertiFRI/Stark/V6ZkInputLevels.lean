import Cryptix.CertiFRI.P3.ZkInputLevels
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The check of the levels of the batches other than the fixed batch on the hiding fixtures

`inAtLayersB` (`Cryptix/CertiFRI/P3/ZkInputLevels.lean`) on the keys and proofs of the three-circuit
hiding fixtures. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkInputLevels

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkInputLevels
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

/-- `inAtLayersB` on a fixture, if its key and proof decode. -/
def inLayersOk (f : Fixture) : Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => inAtLayersB sys p.active p.logDegrees
    | none => false
  | _, _ => false

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all inLayersOk

end CryptixTest.CertiFRI.Stark.V6ZkInputLevels
