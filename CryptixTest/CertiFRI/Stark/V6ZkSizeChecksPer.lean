import Cryptix.CertiFRI.P3.ZkSizeChecksPer
import CryptixTest.CertiFRI.Stark.V6ZkFixedChecks

/-!
# The size conditions of the per-circuit model on the hiding fixtures

`sizeBytes` (`Cryptix/CertiFRI/P3/ZkSizeChecksPer.lean`) holds on the `three_circuit`,
`three_circuit_8ary` and `ultra_compact_400kb_zk` fixtures: every circuit at its own `zkSlices`
and the key's randomizer width, at least four randomizer columns within the widest matrix, at
least two column challenges, and a claimed value. The randomizer group `0` is an opening group
(`oRB`), and the fixed matrices of the key generation fit the first domain (`fixedHB`). Nothing is
proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkSizeChecksPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks Cryptix.CertiFRI.P3.ZkSizeChecks
open Cryptix.CertiFRI.P3.FixedKeygen
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture threeCircuit threeCircuit8ary ultraCompact)
open CryptixTest.CertiFRI.Stark.KeygenZk (tableTrace)
open CryptixTest.CertiFRI.Stark.V6ZkFixedChecks (doubled)

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f => sizeBytes f.system f.proof

/-- The parameters of a fixture, if its key and proof decode: `WR`, `mwPer`, `moPer`, `c1Per`,
`kOpenPer`, and `oRB` at `0` and `fixedHB` on the fixed matrices of the key generation with the
fixed traces `tableTrace 32`. -/
def parts (f : Fixture) : Option (List Nat × Bool × Bool) :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      let sl := zkSlicesAt sys p.active
      let WR := k.randomizerWidth
      let ds := (fixedMats (doubled sys) (tableTrace 32)).map fun m =>
        ({ width := m.width, logHeight := m.logHeight } : Dimensions)
      some ([WR, mwPer sys p.active p.logDegrees sl WR, moPer sys p.active p.logDegrees sl WR,
          c1Per sys p.active p.logDegrees sl WR, kOpenPer sys p.active p.logDegrees sl WR],
        oRB sys p.active p.logDegrees sl WR 0, fixedHB sys p.active p.logDegrees ds)
    | none => none
  | _, _ => none

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  match parts f with
  | some (_, b1, b2) => b1 && b2
  | none => false

end CryptixTest.CertiFRI.Stark.V6ZkSizeChecksPer
