import Cryptix.CertiFRI.P3.ZkShapeOraclePerRows
import CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePer

/-!
# The shape oracle of the per-circuit model

`modelRecRows` is the record of the per-circuit model: every circuit at its own `zkSlices`
quotient slices (opened quotient row `3 · S c`, quotient matrix of `3 · S c` columns), its own
main and lookup columns, `n` published sums and the per-circuit reduced openings. On every
fixture:

* with the fixed columns of each layer in the reduced openings (the public fixed-trace DEEP
  term), the whole record is the real one;
* without them, every field but the reduced openings `rollIns` is the real one.

On the three-circuit fixtures the opened quotient rows are `[24, 12, 12]` (slices `[8, 4, 4]`),
there are `94` claimed values and `5` column challenges.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePerRows

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkShapeOracle
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture fixtures oneCircuit threeCircuit threeCircuit8ary
  ultraCompact)
open CryptixTest.CertiFRI.Stark.V6ZkShapeOracle (real)

/-- The record of the per-circuit model, with or without the fixed columns. -/
def modelRows (f : Fixture) (fix : Bool) : Option ShapeRec :=
  modelRecRows f.system f.claims f.proof fix 4 f.fri.finalPolyLen
    (realIndices f.system f.claims f.proof)

/-- The real record exists and the two records agree on the field. -/
def agreeRows {α : Type} [DecidableEq α] (fix : Bool) (g : ShapeRec → α) : Bool :=
  fixtures.all fun f => (real f).isSome && decide ((real f).map g = (modelRows f fix).map g)

/-! ## The whole record -/

#guard agreeRows true id

/-! ## Without the fixed columns: every field but the reduced openings -/

#guard agreeRows false fun r => { r with rollIns := [] }

/-! ## The fields of the per-circuit slices, one by one -/

#guard agreeRows false (·.opened)
#guard agreeRows false (·.circuits)
#guard agreeRows false (·.claims)
#guard agreeRows false (·.dims)
#guard agreeRows false (·.groups)
#guard agreeRows false (·.perPoint)
#guard agreeRows false (·.inputSalts)
#guard agreeRows false (·.tensor)
#guard agreeRows false (·.absorb)

/-! ## The values on the fixtures -/

#guard fixtures.map (fun f => (modelRows f false).map fun r =>
    ((r.opened.getD 0 []).map (·.getD 0 0), r.absorb.getD 3 0, r.tensor.1)) ==
  [some ([12, 4], 28, 4), some ([24, 12, 12, 4], 94, 5), some ([24, 12, 12, 4], 94, 5),
    some ([24, 12, 12, 4], 94, 5)]

end CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePerRows
