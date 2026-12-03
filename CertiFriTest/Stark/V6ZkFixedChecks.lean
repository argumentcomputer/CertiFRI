import CertiFriP3.ZkFixedChecks
import CertiFriTest.Stark.KeygenZk
import CertiFriTest.Stark.V6ZkSingle

/-!
# The checks of the fixed batch on the hiding fixtures

`slotsB` and `fixLayB` (`CertiFriP3/ZkFixedChecks.lean`) on the keys and proofs of the hiding
single-proof fixtures with their fixed traces `tableTrace n`, the matrices being those of the key
generation (`FixedKeygen.fixedMats` at the blowup of the doubled coset, as
`KeygenZk.fixedMatsZk`). `fixLayB` evaluates the Lagrange formula entry by entry, so it is run on
the fixture of `32` fixed rows. Nothing is proved here.
-/

namespace CertiFriTest.Stark.V6ZkFixedChecks

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.P3.ZkFixedChecks
open CertiFri.P3.FixedKeygen
open CertiFriTest.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)
open CertiFriTest.Stark.KeygenZk (tableTrace)

/-- The system with the blowup of the doubled coset. -/
def doubled (sys : System Goldilocks Digest) : System Goldilocks Digest :=
  { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }

/-- `slotsB` on a fixture, if its key decodes. -/
def slotsOk (f : Fixture) : Bool :=
  match Wire.decodeZkKey f.system with
  | some k =>
    match k.toSystem with
    | some sys => slotsB sys
    | none => false
  | none => false

/-- `fixLayB` on a fixture with the fixed traces `T`, at the matrices of the key generation. -/
def fixLayOk (f : Fixture) (T : FixedTrace Goldilocks) : Bool :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys => fixLayB sys p.active p.logDegrees T (fixedMats (doubled sys) T)
    | none => false
  | _, _ => false

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all slotsOk
#guard fixLayOk threeCircuit (tableTrace 32)
#guard !fixLayOk threeCircuit (tableTrace 16)

end CertiFriTest.Stark.V6ZkFixedChecks
