import Cryptix.CertiFRI.P3.ZkShapeOraclePer
import CryptixTest.CertiFRI.Stark.V6ZkShapeOracle

/-!
# The shape oracle with `n` published sums and per-circuit widths

`modelRecPer` is the model's record at the sizes of `HidingAlgOfAccs.lean` (the `n - 1` masked
sums followed by the public last sum `0`) and of per-circuit widths (each circuit batches its own
main and lookup columns in the reduced openings). On every fixture:

* the published sums and the second absorbed message now agree with the real proof (they
  differed in `V6ZkShapeOracle.lean`: `n` against `n - 1`, `1 + n` against `n`);
* with the per-circuit slice counts of the key (`zkSlices`) and the fixed columns of each layer
  (the public fixed-trace DEEP term), the columns rolled in at each level, at `ζ` and at `g ζ`,
  agree with the real proof. Without the fixed columns they differ exactly by the fixed widths:
  the circuit with a fixed trace of width `2`.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkShapeOracle
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture fixtures oneCircuit threeCircuit threeCircuit8ary
  ultraCompact)
open CryptixTest.CertiFRI.Stark.V6ZkShapeOracle (real)

/-- The model's record with `n` published sums and per-circuit widths, at `S = 11` or at the
key's slice counts. -/
def modelPer (f : Fixture) (perSlices fix : Bool) : Option ShapeRec :=
  modelRecPer f.system f.claims f.proof perSlices fix 11 4 f.fri.finalPolyLen
    (realIndices f.system f.claims f.proof)

/-- The two records have the field and agree on it. -/
def agreePer {α : Type} [DecidableEq α] (perSlices fix : Bool) (g : ShapeRec → α) : Bool :=
  fixtures.all fun f =>
    (real f).isSome && decide ((real f).map g = (modelPer f perSlices fix).map g)

/-! ## Published sums: `n`, the last public -/

#guard agreePer false false (·.accs)
#guard agreePer false false (·.absorb.take 2)
#guard agreePer false false (·.absorb.length)
#guard fixtures.map (fun f => (real f).map fun r => (r.accs, r.absorb.take 2)) ==
  [some (1, [17, 2]), some (3, [35, 4]), some (3, [35, 4]), some (3, [35, 4])]

/-! ## Columns of the reduced openings -/

/- Per-circuit widths and slice counts, with the fixed columns: the roll-ins agree. -/
#guard agreePer true true (·.rollIns)

/- Without the fixed columns, the levels of the circuit with a fixed trace miss its two fixed
columns at both points. -/
#guard (modelPer threeCircuit true false).map (·.rollIns.take 3) ==
  some [(0, 21, 5), (1, 31, 7), (2, 22, 4)]
#guard (modelPer ultraCompact true false).map (·.rollIns.take 2) ==
  some [(0, 21, 5), (1, 53, 11)]

/- The columns at `g ζ` depend on the widths only: they agree at the uniform `S` too. -/
#guard agreePer false true fun r => r.rollIns.map fun x => (x.1, x.2.2)

/- The fields that agreed before still agree. -/
#guard agreePer false false fun r => (r.randW, r.masks, r.logMax, r.schedule, r.finalLen)
#guard agreePer false false fun r => (r.rounds, r.groups, r.inputSalts, r.roundSalts)

end CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePer
