import CryptixTest.CertiFRI.Stark.V6ZkShapeOracle

/-!
# Fixed-trace openings and stage-1 pinning on the hiding single-proof fixtures

**Next-row openings of fixed traces.** multi-stark opens the fixed trace of an active circuit at
`ζ` and at its successor exactly when `System::opens_next_row(ci, Preprocessed)` holds
(`src/prover.rs`, the round of fixed traces; `src/verifier.rs`, `verify_shape`), and that is
`!omit_unused_next_row_openings() || uses_row(Preprocessed, Next)` (`src/system.rs`). The `v6-zk`
configuration (`GoldilocksV6ZkConfig`) keeps the default `omit_unused_next_row_openings = false`,
so `opens_next_row` holds for every circuit of every hiding key, whatever its constraints read.
`openingClaimsZk` and `shapeOkZk` take two points for the fixed trace of every active circuit
and one for that of an inactive circuit, as the prover does.

The table circuit of the three-circuit fixtures reads its fixed columns on the current row only,
and its real proofs still open the fixed trace at two points: a proof under a configuration that
omits unused next-row openings would carry one row there.

**Stage-1 pinning.** A hiding key has no pinning field: `zkKeyParams` sets the flag to `false`
and `encZkKey` writes no flag, so a key with the flag set encodes to the bytes of the same key
without it. Such a key has no system (`ZkKey.toSystem`), fails `ZkKey.paramsOk`, and the hiding
single-proof verifier rejects a profile that asks for pinning.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkOpensNextRow

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ZkShapeOracle
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture fixtures oneCircuit threeCircuit threeCircuit8ary
  ultraCompact profile)

/-- Some node of the circuit's graph reads its fixed trace at the next row
(`uses_row(Preprocessed, Next)`). -/
def usesFixedNext (c : KeyCircuit) : Bool :=
  c.graph.nodes.any fun
    | .var col => col.source == .preprocessed && col.next
    | _ => false

/-- Per circuit with a fixed trace: the circuit, whether a node reads its fixed trace at the
next row, whether it is active, the number of opened fixed rows in the proof and the number of
points of its fixed claim in `openingClaimsZk` at the verifier's `ζ`. -/
def fixedRec (f : Fixture) : Option (List (Nat × Bool × Bool × Nat × Nat)) := do
  let k ← decodeZkKey f.system
  let sys ← k.toSystem
  let cs ← decodeClaims f.claims
  let p ← decodeZkSingle f.proof
  let claims := (realRun k sys cs p).1
  let fixedClaims := (claims[3]?.map (·.matrices)).getD #[]
  let slots := (List.range sys.circuits.size).filterMap fun ci =>
    (k.key.preprocessedIndices.getD ci none).map fun s => (ci, s)
  pure <| slots.map fun (ci, s) =>
    (ci, usesFixedNext (k.key.circuits.getD ci default), p.active.getD ci false,
      (p.preprocessedOpened.getD s #[]).size, (fixedClaims[s]?.map (·.points.size)).getD 0)

/-! ## Next-row openings -/

#guard fixtures.all fun f => (fixedRec f).isSome

/-- The guarded oracle field: every active fixed trace is opened and claimed at two points and
every inactive one at one, whether or not a node reads the next fixed row. -/
def opensNextRowAlways (f : Fixture) : Bool :=
  ((fixedRec f).getD []).all fun (_, _, act, rows, pts) =>
    if act then rows == 2 && pts == 2 else rows == 1 && pts == 1

#guard fixtures.all opensNextRowAlways

#guard fixedRec oneCircuit == some []
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  fixedRec f == some [(1, false, true, 2, 2)]

/-- The count of fixed rows a configuration omitting unused next-row openings would give. -/
def rowsIfOmitted (usesNext act : Bool) : Nat :=
  if act then 1 + (if usesNext then 1 else 0) else 1

-- Some fixture has an active fixed trace whose real row count differs from that count.
#guard fixtures.any fun f =>
  ((fixedRec f).getD []).any fun (_, un, act, rows, _) => rows != rowsIfOmitted un act

/-! ## Stage-1 pinning is off -/

/-- The fixture's key, with the pinning flag set. -/
def pinnedKey (f : Fixture) : Option ZkKey :=
  (decodeZkKey f.system).map fun k =>
    { k with key := { k.key with params := { k.key.params with stage1Pinning := true } } }

-- The guarded oracle field `pinning = off`.
#guard fixtures.all fun f =>
  (decodeZkKey f.system).any fun k => !k.key.params.stage1Pinning

#guard fixtures.all fun f =>
  (pinnedKey f).any fun k =>
    (encodeZkKey k).data == f.system.data && k.toSystem.isNone && !k.paramsOk
      && (decodeZkKey (encodeZkKey k)).any fun k' => !k'.key.params.stage1Pinning

#guard fixtures.all fun f =>
  !({ profile f with stage1Pinning := true } : Profile).verifyBytesZkSingle f.system f.claims
    f.proof

end CryptixTest.CertiFRI.Stark.V6ZkOpensNextRow
