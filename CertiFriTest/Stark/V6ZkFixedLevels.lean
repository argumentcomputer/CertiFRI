import CertiFriP3.ZkFixedLevels
import CertiFriP3.ZkShapeOracle
import CertiFriTest.Stark.V6ZkSingle

/-!
# The checks of the levels and the weights of the fixed batch on the hiding fixtures

`fixAtLayersB` and `fixCoverB` (`CertiFriP3/ZkFixedLevels.lean`) on the keys and proofs of the
three-circuit hiding fixtures. `fixCoverB` runs on the claim shape of the model
(`ZkShapeOracle.modelClaims`, with `S = 11` quotient slices and `WR = 4` randomizer columns as in
`V6ZkShapeOracle.lean`), with the record bounds `mw = maxWidth` and
`mo = maxOpeningsPerHeight` of that shape; with no opening weight (`mo = 0`) it fails, since the
fixed batch is opened on a level of the schedule. Nothing is proved here.
-/

namespace CertiFriTest.Stark.V6ZkFixedLevels

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.P3.ZkFixedLevels
open CertiFri.P3.ZkConcreteChecks CertiFri.P3.ZkShapeOracle
open CertiFriTest.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)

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

end CertiFriTest.Stark.V6ZkFixedLevels
