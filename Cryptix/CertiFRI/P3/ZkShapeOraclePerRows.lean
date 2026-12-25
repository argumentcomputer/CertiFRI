import Cryptix.CertiFRI.P3.ZkShapeOraclePer

/-!
# The model's shape record of the per-circuit model

`modelRecRowsOf` is the record of the per-circuit model (`HidingHeightsPer`,
`WholeProofZkConcreteMainPer.lean`): circuit `c` has its own `sl c` quotient slices, so

* its opened quotient row has `3 · sl c` entries (`zeroSizesPer`, the sizes of the per-circuit
  `zeroOpened`), and the circuits' slice counts are read off those rows;
* its matrix of the quotient batch has `3 · sl c` columns (`honestWidthPer`, the widths of the
  per-circuit `honestVals`);
* the claims, the claimed values, the opening groups, the tensor schedule and the absorbed
  messages are those of the shard proof of these opened values (`modelShardPer`,
  `modelClaimsPer`);

with the `n` published sums and the per-circuit reduced openings of `modelRecPerOf`. The main and
lookup rows were already per-circuit in `zeroSizes`. The definitions mirror those of
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfObsPer.lean` and `HidingAlgOfValuesPer.lean`. Nothing
is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkShapeOracle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.ZkConcreteChecks

section Model

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The row sizes of the per-circuit `zeroOpened n S P WR (keyClPer pk) (keyPre pk fv ch)` at
the slice counts `sl`, as `[quotient, fixed, main, lookup]`. -/
def zeroSizesPer (sl : Nat → Nat) (WR : Nat) : List (List (List Nat)) :=
  let n := nAct active
  let P := n - 1
  let mw (c : Nat) := (circAt sys active c).mainWidth
  let sw (c : Nat) := (circAt sys active c).stage2Width
  [(List.range n).map (fun c => [sl c * 3]) ++ [[WR]],
    preSizes sys active,
    (List.range n).map fun c => [mw c, mw c],
    (List.range n).map (fun c => [sw c, sw c]) ++ (if 1 < n then [[P * 3]] else [])]

/-- The model's shard proof at the reference run with the per-circuit opened values of zeros. -/
def modelShardPer (sl : Nat → Nat) (WR : Nat) : ZkShardProof :=
  let sz := zeroSizesPer sys active sl WR
  { refShard active ld with
    quotientOpened := zerosOf (sz.getD 0 [])
    preprocessedOpened := zerosOf (sz.getD 1 [])
    stage1Opened := zerosOf (sz.getD 2 [])
    stage2Opened := zerosOf (sz.getD 3 []) }

/-- The model's claims at the per-circuit opened values of zeros. -/
def modelClaimsPer (sl : Nat → Nat) (WR : Nat) :
    Array (CommitmentOpening GoldilocksExt3 Digest) :=
  openingClaimsZk sys (modelShardPer sys active ld sl WR) GoldilocksExt3.zero

/-- The widths of the rows of matrix `j` of input batch `b` of the per-circuit honest content:
the main columns, the lookup columns then the `3 P` mask columns, the `3 · sl j` slice
coordinates then the `WR` randomizer columns. -/
def honestWidthPer (sl : Nat → Nat) (WR b j : Nat) : Nat :=
  let n := nAct active
  if b = 0 then (if j < n then (circAt sys active j).mainWidth else 0)
  else if b = 1 then
    (if j < n then (circAt sys active j).stage2Width else if j = n then (n - 1) * 3 else 0)
  else if b = 2 then (if j < n then sl j * 3 else if j = n then WR else 0)
  else 0

/-- The input batches of the per-circuit model, with the key's fixed batch from the claims. -/
def modelDimsPer (sl : Nat → Nat) (WR : Nat) : List (List (Nat × Nat)) :=
  let lb := sys.fri.logBlowup
  let sh := claimShape (modelClaimsPer sys active ld sl WR)
  (List.range sh.length).map fun b =>
    let ds := (logDegs sys active ld).getD b []
    if b < 3 then (List.range ds.length).map fun j => (ds.getD j 0 + lb,
      honestWidthPer sys active sl WR b j)
    else (sh.getD b []).map fun m => (m.logDegree + lb, m.width)

/-- **The record of the per-circuit model**, at the slice counts `sl`, with the fixed columns of
each layer in the reduced openings when `fix`. -/
def modelRecRowsOf (sl : Nat → Nat) (fix : Bool) (WR D : Nat) (cs : Array (Array Goldilocks))
    (idx : Array Nat) : ShapeRec :=
  let lb := sys.fri.logBlowup
  let n := nAct active
  let cl := modelClaimsPer sys active ld sl WR
  let sh := claimShape cl
  let ar := sched sys active ld
  let lm := logMax sys active ld
  let op := zeroSizesPer sys active sl WR
  let dims := modelDimsPer sys active ld sl WR
  let p := modelShardPer sys active ld sl WR
  { circuits := circsOf sys active ld op
    randW := WR
    masks := if 1 < n then n - 1 else 0
    accs := accsPer active
    opened := op
    claims := shapeTriples sh
    dims := dims
    logMax := lm
    schedule := ar
    finalLen := D
    rounds := roundsOf lm ar
    rollIns := modelRollInsPer sys active ld sl fix WR
    groups := claimGroups lb sh ar
    perPoint := perPointOf sh
    inputSalts := dims.map fun ds =>
      saltsOf ds (idx.map fun i => i >>> (lm - (ds.map (·.1)).foldr max 0))
    roundSalts := (List.range ar.length).map fun i =>
      saltsOf [(lm - cumLogArity ar (i + 1), 2 ^ ar.getD i 1)]
        (idx.map fun t => t >>> cumLogArity ar (i + 1))
    saltLen := DomainSep.saltLen
    powBits := (sys.fri.commitPowBits, sys.fri.queryPowBits)
    numQueries := sys.fri.numQueries
    tensor := (tensorNumChallenges (maxWidth sh), tensorNumChallenges (maxOpeningsPerHeight lb sh))
    absorb := [(firstMessage (EF := GoldilocksExt3) sys p cs).length,
        1 + accsPer active, 1, (claimValues cl).size]
      ++ ar.map (fun _ => 1) ++ [D + ar.length]
    inputShift := dims.map fun ds => lm - (ds.map (·.1)).foldr max 0
    roundShift := roundShifts ar }

/-- The record of the per-circuit model for key and proof bytes, every circuit at its own
`zkSlices`. -/
def modelRecRows (vk claims proof : ByteArray) (fix : Bool) (WR D : Nat) (idx : Array Nat) :
    Option ShapeRec := do
  let k ← decodeZkKey vk
  let sys ← k.toSystem
  let cs ← decodeClaims claims
  let p ← decodeZkSingle proof
  pure (modelRecRowsOf sys p.active p.logDegrees (fun c => (circAt sys p.active c).zkSlices) fix
    WR D cs idx)

end Model

end Cryptix.CertiFRI.P3.ZkShapeOracle
