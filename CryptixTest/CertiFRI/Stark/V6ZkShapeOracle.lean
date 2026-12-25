import Cryptix.CertiFRI.P3.ZkShapeOracle
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The shape oracle on the hiding single-proof fixtures

For each fixture of `V6ZkSingle.lean`, `realRec` reads the shape record off the decoded key,
claims and proof with the verifier's functions, and `modelRec` computes the record of the model
at the key's system, the proof's bitmap and log trace heights, the claims and the same query
indices, with `S = 11` quotient slices (the least `S` for which `keyOkB` holds on the three-circuit
keys, `V6ZkConcrete.lean`), `WR = 4` randomizer columns and `D = finalPolyLen` final
coefficients (`WR` and `D` are free in the model and set to the key's values).

Each field on which the two agree is checked equal on every fixture. Each field on which they
differ is checked at its exact real and model values, so that a change of either side shows.
The one-circuit fixture has a single layer and lies outside `KeyOk`; it is compared all the
same.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkShapeOracle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkShapeOracle
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture fixtures oneCircuit threeCircuit threeCircuit8ary
  ultraCompact)

/-- The record of the fixture's real proof. -/
def real (f : Fixture) : Option ShapeRec := realRec f.system f.claims f.proof

/-- The record of the model at the fixture's key and claims. -/
def model (f : Fixture) : Option ShapeRec :=
  modelRec f.system f.claims f.proof 11 4 f.fri.finalPolyLen
    (realIndices f.system f.claims f.proof)

/-- A field of both records. -/
def both {α : Type} (f : Fixture) (g : ShapeRec → α) : Option α × Option α :=
  ((real f).map g, (model f).map g)

/-- The two records have the field and agree on it. -/
def agree {α : Type} [DecidableEq α] (g : ShapeRec → α) : Bool :=
  fixtures.all fun f => (real f).isSome && decide ((real f).map g = (model f).map g)

/-- The circuit fields other than the quotient slices. -/
def circNoSlices (r : ShapeRec) : List (Bool × Nat × Nat × Nat × Nat) :=
  r.circuits.map fun c => (c.active, c.logDeg, c.mainW, c.stage2W, c.fixedW)

/-! ## The real records decode, and the model's `S = 11` is the least slice count of `KeyOk` -/

#guard fixtures.all fun f => (real f).isSome && (model f).isSome

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  ZkConcreteChecks.keyOkBytes f.system f.proof 11 2 0 32 &&
    !ZkConcreteChecks.keyOkBytes f.system f.proof 10 2 0 32

/-! ## Fields that agree -/

#guard agree circNoSlices
#guard agree (·.randW)
#guard agree (·.masks)
#guard agree fun r => (r.opened.getD 1 [], r.opened.getD 2 [], r.opened.getD 3 [])
#guard agree fun r => (r.claims.getD 0 [], r.claims.getD 1 [], r.claims.getD 3 [])
#guard agree fun r => (r.dims.getD 0 [], r.dims.getD 1 [], r.dims.getD 3 [])
#guard agree (·.dims.length)
#guard agree fun r => r.dims.map (·.map (·.1))
#guard agree (·.logMax)
#guard agree (·.schedule)
#guard agree (·.finalLen)
#guard agree (·.rounds)
#guard agree fun r => r.rollIns.map (·.1)
#guard agree fun r => r.rollIns.map fun x => decide (x.2.1 = 0)
#guard agree (·.groups)
#guard agree (·.perPoint.2)
#guard agree (·.inputSalts)
#guard agree (·.roundSalts)
#guard agree (·.saltLen)
#guard agree (·.powBits)
#guard agree (·.numQueries)
#guard agree (·.tensor.2)
#guard agree fun r => (r.absorb.getD 0 0, r.absorb.getD 2 0, r.absorb.drop 4)
#guard agree (·.absorb.length)
#guard agree (·.inputShift)
#guard agree (·.roundShift)

/- The real values of the agreeing scalar fields. -/
#guard fixtures.map (fun f => (real f).map fun r => (r.logMax, r.schedule, r.finalLen)) ==
  [some (8, [1, 1, 1, 1, 1, 1], 1), some (10, [1, 1, 1, 1, 1, 1, 1, 1], 1),
    some (12, [1, 1, 3, 3], 4), some (15, [1, 2], 256)]
#guard fixtures.map (fun f => (real f).map fun r => (r.randW, r.masks, r.saltLen)) ==
  [some (4, 0, DomainSep.saltLen), some (4, 2, DomainSep.saltLen),
    some (4, 2, DomainSep.saltLen), some (4, 2, DomainSep.saltLen)]
#guard fixtures.map (fun f => (real f).map fun r => (r.powBits, r.numQueries, r.tensor.2)) ==
  [some ((2, 4), 8, 3), some ((2, 4), 8, 3), some ((0, 4), 8, 3), some ((0, 30), 55, 4)]
#guard fixtures.map (fun f => (real f).map (·.rollIns.map (·.1))) ==
  [some [0, 1, 2, 3, 4, 5, 6], some [0, 1, 2, 3, 4, 5, 6, 7, 8], some [0, 1, 2, 5, 8],
    some [0, 1, 3]]
#guard fixtures.map (fun f => (real f).map (·.groups)) ==
  [some [(4, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    some [(4, 2), (3, 2), (5, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    some [(4, 2), (3, 2), (5, 3), (0, 0), (0, 0)], some [(4, 2), (8, 5), (0, 0)]]

/-! ## Fields that differ, at their real and model values -/

/- Quotient slices per circuit: `zkSlices` of each circuit against the uniform `S`. -/
#guard both oneCircuit (·.circuits.map (·.slices)) == (some [4], some [11])
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  both f (·.circuits.map (·.slices)) == (some [8, 4, 4], some [11, 11, 11])

/- Published sums: `n` against `P = n - 1`. -/
#guard both oneCircuit (·.accs) == (some 1, some 0)
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  both f (·.accs) == (some 3, some 2)

/- The opened quotient rows, the quotient claims and the quotient matrices. -/
#guard both oneCircuit (·.opened.getD 0 []) == (some [[12], [4]], some [[33], [4]])
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  both f (·.opened.getD 0 []) == (some [[24], [12], [12], [4]], some [[33], [33], [33], [4]])
#guard both threeCircuit (·.dims.getD 2 []) ==
  (some [(9, 24), (8, 12), (10, 12), (10, 4)], some [(9, 33), (8, 33), (10, 33), (10, 4)])
#guard both ultraCompact (·.claims.getD 2 []) ==
  (some [(10, 24, 1), (10, 12, 1), (11, 12, 1), (11, 4, 1)],
    some [(10, 33, 1), (10, 33, 1), (11, 33, 1), (11, 4, 1)])

/- The columns rolled in at each level, at `ζ` and at `g ζ`: the model batches `keyW` columns
per circuit and `3 S` slice coordinates, and no fixed columns. -/
#guard both oneCircuit (·.rollIns.take 1) == (some [(0, 22, 6)], some [(0, 43, 6)])
#guard both threeCircuit (·.rollIns.take 3) ==
  (some [(0, 21, 5), (1, 31, 7), (2, 24, 6)], some [(0, 44, 7), (1, 40, 7), (2, 46, 7)])
#guard both threeCircuit8ary (·.rollIns.take 3) ==
  (some [(0, 21, 5), (1, 31, 7), (2, 24, 6)], some [(0, 44, 7), (1, 40, 7), (2, 46, 7)])
#guard both ultraCompact (·.rollIns.take 2) ==
  (some [(0, 21, 5), (1, 55, 13)], some [(0, 44, 7), (1, 86, 14)])

/- Claimed values at `ζ`. -/
#guard both oneCircuit (·.perPoint.1) == (some 22, some 43)
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  both f (·.perPoint.1) == (some 76, some 127)

/- Column challenges of the tensor schedule. -/
#guard both oneCircuit (·.tensor.1) == (some 4, some 6)
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  both f (·.tensor.1) == (some 5, some 6)

/- Absorbed lengths: the first message, the lookup commitment with the published sums, the
quotient commitment, the claimed values. -/
#guard both oneCircuit (·.absorb.take 4) == (some [17, 2, 1, 28], some [17, 1, 1, 49])
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  both f (·.absorb.take 4) == (some [35, 4, 1, 94], some [35, 3, 1, 145])

/-! ## The coset shift of the roll-ins

At level `j`, the model evaluates the rolled-in layer at `sc · t · ω` with `t = s ^ (2 ^ j)` and
`sc = s ^ (1 - 2 ^ j)` (`recSc`, `recT`); the verifier reads the reduced opening at the coset point
`s · ω`. They agree at every query of every fixture and every roll-in level. -/

/-- The model's rescaled point against the verifier's coset point, at level `j`. -/
def shiftOk (n j idx : Nat) : Bool :=
  let s : Goldilocks := TwoAdicOps.cosetShift
  let w : Goldilocks := domainPoint (F := Goldilocks) n j (idx >>> j)
  (fieldPow s (2 ^ j - 1))⁻¹ * fieldPow s (2 ^ j) * w == s * w

#guard fixtures.all fun f =>
  match real f with
  | some r =>
    (realIndices f.system f.claims f.proof).all fun idx =>
      (r.rollIns.filter fun x => x.2.1 != 0).all fun x => shiftOk r.logMax x.1 idx
  | none => false

/-! ## Rounds and layers

On every fixture the model's roll-in of layer `k + 1` after round `k` lands at the verifier's level
`cumLogArity (k + 1)`, the level of that layer (the field `rollIns`, first components). It does
so because consecutive layers are one round apart. With layers two rounds apart, the
three-circuit key at log trace heights `7, 5, 5` (binary folding), the verifier rolls the lower
layer in at round `2` (level `2`) and the model at round `1`, where the verifier's level `1` has
no claim. -/

/-- The model's roll-ins and the verifier's levels of the model's claims, on the three-circuit
key at log trace heights `7, 5, 5`. -/
def twoApart : Option (List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) := do
  let k ← Wire.decodeZkKey threeCircuit.system
  let sys ← k.toSystem
  let a := #[true, true, true]
  let ld := #[7, 5, 5]
  pure ((modelRecOf sys a ld 11 4 1 #[] #[]).rollIns.take 3,
    (claimRollIns 2 (claimShape (modelClaims sys a ld 11 4))
      (ZkConcreteChecks.sched sys a ld)).take 3)

#guard twoApart == some ([(0, 44, 7), (2, 86, 14), (2, 0, 0)], [(0, 44, 7), (1, 0, 0), (2, 83, 11)])

end CryptixTest.CertiFRI.Stark.V6ZkShapeOracle
