import Cryptix.CertiFRI.P3.ZkConcreteChecksTight
import CryptixTest.CertiFRI.Stark.V6ZkSlicesFit

/-!
# The key conditions with per-circuit slices on the hiding fixtures

`keyOkTightBytes` (`Cryptix/CertiFRI/P3/ZkConcreteChecksTight.lean`) on the `three_circuit`,
`three_circuit_8ary` and `ultra_compact_400kb_zk` fixtures, with `P = 2` published sums,
`fuel = 0` and `nF = 32` salted FRI rounds.

Each circuit at its own `zkSlices` (8, 4, 4) meets the conditions, as does a common `S = 8`. The
least common `S` is 5, 5 and 6 on the three fixtures. `numBoundB` takes the values of `numBound`
(`V6ZkSlicesFit.lean`) on every circuit.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkSlicesFitTight

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture)
open CryptixTest.CertiFRI.Stark.V6ZkSlicesFit (fixtures)

/-- The check with every circuit at its own `zkSlices`. -/
def checkOwn (f : Fixture) : Bool := keyOkTightBytes f.system f.proof 2 0 32

/-- The check with every circuit at `S` slices. -/
def checkAt (f : Fixture) (S : Nat) : Bool :=
  keyOkTightBytesWith f.system f.proof (fun _ _ _ => S) 2 0 32

#guard fixtures.all checkOwn
#guard fixtures.all (checkAt · 8)
#guard fixtures.map (fun f => ((List.range 16).find? (checkAt f)).getD 0) = [5, 5, 6]
#guard fixtures.all fun f => !keyOkTightBytes f.system f.proof 1 0 32

/-- `numBoundB` on each active circuit of a fixture. -/
def tightRows (f : Fixture) : List Nat :=
  match Wire.decodeZkKey f.system, Wire.decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      let ld := p.logDegrees
      let km := ld.foldl min 64
      (List.range (activeIndices p.active).length).map fun c =>
        let k := ld.getD c 0
        numBoundB (2 * 2 ^ k - 1) (2 ^ k - 1) (2 * 2 ^ km - 1) (circAt sys p.active c)
    | none => []
  | _, _ => []

#guard fixtures.map tightRows =
  [[381, 157, 510], [1533, 637, 2046], [3580, 2557, 4094]]

end CryptixTest.CertiFRI.Stark.V6ZkSlicesFitTight
