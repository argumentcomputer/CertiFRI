import Cryptix.CertiFRI.P3.ZkCompleteChecks
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The key conditions of completeness on the hiding single-proof fixtures

`completeKeyBytes` (`Cryptix/CertiFRI/P3/ZkCompleteChecks.lean`) on the `one_circuit`, `three_circuit`,
`three_circuit_8ary` and `ultra_compact_400kb_zk` fixtures at their hiding profiles: the widths
and the opened values of reference read off the proof, rounds of widths `2 ^ a_i`, `P + 1` the
number of published sums, the final polynomial of the key's length and the bound `boundOf`.

The opened values of zeros `zeroOpenedB` with the proof's column widths, per-circuit slice
widths, mask and randomizer widths have the sizes of the proof's opened values, and the checks
hold on them too. The batch of the fixed traces (`fixedB`, the runnable part of `FixedOk`)
has a matrix and the widths of the opened fixed traces on the three fixtures with a fixed table.
A common slice width holds only on `one_circuit`: the three circuits of the
other fixtures open `8`, `4` and `4` slices.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkCompleteChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ZkConcreteChecks
open Cryptix.CertiFRI.P3.ZkCompleteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture fixtures profile)

#guard fixtures.length = 4
#guard fixtures.all fun f => completeKeyBytes (profile f) f.system f.claims f.proof

/-- The opened values of zeros with the widths of the proof `p`, slice widths `qW`. -/
def zeroOf (p : ZkShardProof) (qW : Nat → Nat) : OpenedB :=
  let n := p.stage1Opened.size
  zeroOpenedB n (p.intermediateAccumulators.size - 1) (rowWidth p.quotientOpened n)
    (fun c => rowWidth p.stage1Opened c) (fun c => rowWidth p.stage2Opened c) (fun c => qW c)
    p.preprocessedOpened

/-- The checks on the opened values of zeros, with the proof's slice widths, and whether their
sizes are those of the proof; with a common slice width `S` if `common`. -/
def zeroRow (f : Fixture) (common : Bool) : Bool × Bool :=
  match decodeZkKey f.system, decodeClaims f.claims, decodeZkSingle f.proof with
  | some k, some cl, some p =>
    match k.toSystem with
    | some sys =>
      let qW : Nat → Nat := fun c =>
        if common then rowWidth p.quotientOpened 0 else rowWidth p.quotientOpened c
      let o := zeroOf p qW
      let D := sys.fri.finalPolyLen
      (sizesB o == sizesB (openedOf p),
        completeKeyB sys p.active p.logDegrees (profile f) cl k.hidingParams
          (rowWidth p.stage1Opened) (rowWidth p.stage2Opened) (rowWidth p.quotientOpened)
          (fun i => 2 ^ (sched sys p.active p.logDegrees).getD i 1)
          (p.intermediateAccumulators.size - 1) D (boundOf sys p D) o)
    | none => (false, false)
  | _, _, _ => (false, false)

#guard fixtures.all fun f => zeroRow f false == (true, true)
#guard fixtures.map (fun f => (zeroRow f true).1) = [true, false, false, false]

/-- The checks on the batch of the fixed traces, with the widths of the proof's opened fixed
traces, if the system has a fixed commitment; `none` if it has none. -/
def fixedRow (f : Fixture) : Option Bool :=
  match decodeZkKey f.system, decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      if sys.preprocessedCommit.isSome then
        some (fixedB sys p.active p.logDegrees (openedOf p) (rowWidth p.preprocessedOpened))
      else none
    | none => some false
  | _, _ => some false

#guard fixtures.map fixedRow = [none, some true, some true, some true]

/-- The number of active circuits, slice widths, sums and folding rounds of a fixture. -/
def facts (f : Fixture) : List Nat :=
  match decodeZkKey f.system, decodeZkSingle f.proof with
  | some k, some p =>
    match k.toSystem with
    | some sys =>
      [p.stage1Opened.size] ++ (List.range p.stage1Opened.size).map (rowWidth p.quotientOpened) ++
        [p.intermediateAccumulators.size, (sched sys p.active p.logDegrees).length,
          sys.fri.finalPolyLen]
    | none => []
  | _, _ => []

#guard fixtures.map facts = [[1, 12, 1, 6, 1], [3, 24, 12, 12, 3, 8, 1], [3, 24, 12, 12, 3, 4, 4],
  [3, 24, 12, 12, 3, 2, 256]]

end CryptixTest.CertiFRI.Stark.V6ZkCompleteChecks
