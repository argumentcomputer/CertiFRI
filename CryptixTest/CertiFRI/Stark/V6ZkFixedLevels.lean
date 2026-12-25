import Cryptix.CertiFRI.P3.ZkFixedLevels
import Cryptix.CertiFRI.P3.ZkShapeOracle
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The checks of the levels and the weights of the fixed batch on the hiding fixtures

`fixAtLayersB` and `fixCoverB` (`Cryptix/CertiFRI/P3/ZkFixedLevels.lean`) on the keys and proofs of the
three-circuit hiding fixtures. `fixCoverB` runs on the claim shape of the model
(`ZkShapeOracle.modelClaims`, with `S = 11` quotient slices and `WR = 4` randomizer columns as in
`V6ZkShapeOracle.lean`), with the record bounds `mw = maxWidth` and
`mo = maxOpeningsPerHeight` of that shape; with no opening weight (`mo = 0`) it fails, since the
fixed batch is opened on a level of the schedule. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkFixedLevels

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkFixedLevels
open Cryptix.CertiFRI.P3.ZkConcreteChecks Cryptix.CertiFRI.P3.ZkShapeOracle
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

/-- `fixAtLayersB` on a fixture, if its key and proof decode. -/
def atLayersOk (f : Fixture) : Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => fixAtLayersB sys p.active p.logDegrees
    | none => false
  | _, _ => false

/-- `fixCoverB` on a fixture at the model's claim shape, with the record bounds `mw` and `mo`
given by the shape. -/
def coverOk (f : Fixture) (mw mo : ClaimShape → Nat → Nat) : Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      let sh := claimShape (modelClaims sys p.active p.logDegrees 11 4)
      let lb := sys.fri.logBlowup
      fixCoverB lb (logMax sys p.active p.logDegrees) (sched sys p.active p.logDegrees) sh
        (mw sh lb) (mo sh lb)
    | none => false
  | _, _ => false

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all atLayersOk
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  coverOk f (fun sh _ => maxWidth sh) (fun sh lb => maxOpeningsPerHeight lb sh)
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  !coverOk f (fun sh _ => maxWidth sh) (fun _ _ => 0)

end CryptixTest.CertiFRI.Stark.V6ZkFixedLevels
