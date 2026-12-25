import Cryptix.CertiFRI.P3.ZkConcreteChecks
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle

/-!
# The shape record of a hiding single proof, read off a real proof and off the model

A `ShapeRec` collects every size of a hiding single proof that the verifier reads: per circuit
the activation bit, the log trace height, the widths of the main, lookup and fixed traces and
the number of quotient slices; the randomizer width, the number of boundary masks and of
published sums; the sizes of the opened values and the shape of the opening claims; the
heights and widths of the committed matrices; the folding schedule, the heights and widths of
the round codewords and the length of the final polynomial; per FRI level `cum r` the opening
groups and the columns rolled in at each of the two points; the salts of every pruned opening;
the grinding bits, the number of queries and of tensor challenges; the lengths of the absorbed
messages; and the shifts of the query indices read off each input batch and each round.

* `realRec`: the record of a decoded key, claims and proof, through the verifier's own
  functions (`openingClaimsZk`, `scheduleOfShape`, `levelOpenings`, `firstMessage`, the
  transcript of `transcriptFromTensorMulti` for the query indices);
* `modelRec`: the record of the model at the key's bitmap and log trace heights: the opened
  values of the zeros of the layout (`zeroOpened` at `keyCl`, `keyPre`), `P = n - 1` published
  sums, `S` quotient slices per circuit, a randomizer of `WR` columns, the matrices of
  `layBatch` with the widths of the honest rows, the rounds of `pubSchedule` with rows of
  `2 ^ a` entries, a final polynomial of `D` coefficients, the salts of the salted trees of these
  matrices at the same query indices, and the reduced openings of the model's layers: layer
  `h` (level `keyLvl h`) batches the `w = keyW` columns of each circuit of the layer at `ζ` and
  `g ζ`, their `3 S` slice coordinates and, on the last layer, the `3 P` mask coordinates at
  `ζ`; layer `0` also the `WR` randomizer columns; layer `k + 1` rolls in after round `k`
  (`mrLayer`, `mrRescale`), and nothing rolls in after round `R`.

The definitions mirror those of `Proofs/CryptixProofs/CertiFRI/Exec/Zk/*` (see
`Proofs/CryptixProofs/CertiFRI/Exec/Zk/ZkShapeOracleMirror.lean`). Nothing is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkShapeOracle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.ZkConcreteChecks

/-- The sizes of one circuit: activation bit, log trace height (zero when inactive), main,
lookup and fixed widths, quotient slices. -/
structure CircRec where
  active : Bool
  logDeg : Nat
  mainW : Nat
  stage2W : Nat
  fixedW : Nat
  slices : Nat
  deriving DecidableEq, Repr

/-- **The shape record.** -/
structure ShapeRec where
  circuits : List CircRec
  randW : Nat
  masks : Nat
  accs : Nat
  /-- Row sizes of the opened values: quotient, fixed, main, lookup groups. -/
  opened : List (List (List Nat))
  /-- Per batch, per matrix: log degree, width, number of points. -/
  claims : List (List (Nat × Nat × Nat))
  /-- Per input batch, per matrix: committed log height and width. -/
  dims : List (List (Nat × Nat))
  logMax : Nat
  schedule : List Nat
  finalLen : Nat
  /-- Per round: log height and width of the codeword, entries per sibling row. -/
  rounds : List (Nat × Nat × Nat)
  /-- Per FRI level `cum r`, `r ≤ rounds`: the level, columns at `ζ`, columns at `g ζ`. -/
  rollIns : List (Nat × Nat × Nat)
  /-- Per FRI level: opening groups at the first and at the second point. -/
  groups : List (Nat × Nat)
  /-- Openings per point: the claimed values at `ζ`, at the successors. -/
  perPoint : Nat × Nat
  inputSalts : List (List Nat)
  roundSalts : List (List Nat)
  saltLen : Nat
  powBits : Nat × Nat
  numQueries : Nat
  /-- Column and opening challenges of the tensor schedule. -/
  tensor : Nat × Nat
  /-- The lengths of the absorbed messages, in order. -/
  absorb : List Nat
  /-- Per input batch: the shift of the query index. -/
  inputShift : List Nat
  /-- Per round: shift to the read position, shift to the read row, log arity. -/
  roundShift : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-! ## Common pieces -/

section Common

variable (sys : System Goldilocks Digest)

/-- The claim shape as triples. -/
def shapeTriples (sh : ClaimShape) : List (List (Nat × Nat × Nat)) :=
  sh.map (·.map fun m => (m.logDegree, m.width, m.numPoints))

/-- The committed dimensions of the claims. -/
def shapeDims (lb : Nat) (sh : ClaimShape) : List (List (Nat × Nat)) :=
  sh.map (·.map fun m => (m.logDegree + lb, m.width))

/-- The first domain of a claim shape. -/
def logMaxOf (lb : Nat) (sh : ClaimShape) : Nat := logMaxHeight lb sh

/-- The matrices of level `j` of a claim shape. -/
def atLevel (lb : Nat) (sh : ClaimShape) (j : Nat) : List MatrixShape :=
  sh.flatten.filter fun m => m.logDegree + lb + j == logMaxOf lb sh

/-- Columns at the first and second point of the matrices of level `j`. -/
def colsAt (lb : Nat) (sh : ClaimShape) (j : Nat) : Nat × Nat :=
  (((atLevel lb sh j).map fun m => if 1 ≤ m.numPoints then m.width else 0).sum,
    ((atLevel lb sh j).map fun m => if 2 ≤ m.numPoints then m.width else 0).sum)

/-- Opening groups at the first and second point at level `j`. -/
def groupsAt (lb : Nat) (sh : ClaimShape) (j : Nat) : Nat × Nat :=
  (((atLevel lb sh j).filter fun m => 1 ≤ m.numPoints).length,
    ((atLevel lb sh j).filter fun m => 2 ≤ m.numPoints).length)

/-- The real roll-ins: the columns of the claims at each level `cum r`. -/
def claimRollIns (lb : Nat) (sh : ClaimShape) (arities : List Nat) : List (Nat × Nat × Nat) :=
  (List.range (arities.length + 1)).map fun r =>
    let j := cumLogArity arities r
    (j, colsAt lb sh j)

/-- Opening groups at each level `cum r`. -/
def claimGroups (lb : Nat) (sh : ClaimShape) (arities : List Nat) : List (Nat × Nat) :=
  (List.range (arities.length + 1)).map fun r => groupsAt lb sh (cumLogArity arities r)

/-- Claimed values at the first point and at the second. -/
def perPointOf (sh : ClaimShape) : Nat × Nat :=
  ((sh.flatten.map fun m => if 1 ≤ m.numPoints then m.width else 0).sum,
    (sh.flatten.map fun m => if 2 ≤ m.numPoints then m.width else 0).sum)

/-- The salts of a pruned salted opening of matrices of dimensions `dims` at `indices`: one
group per distinct height, tallest first, one salt per distinct node above the queries. -/
def saltsOf (dims : List (Nat × Nat)) (indices : Array Nat) : List Nat :=
  let ds : List Dimensions := dims.map fun d => ⟨d.2, d.1⟩
  let top := Merkle.maxLogHeight ds
  (saltGroups ds).map fun h => (saltNodes (top - h) indices).length

/-- The row sizes of opened values. -/
def sizes3 (a : Array (Array (Array GoldilocksExt3))) : List (List Nat) :=
  a.toList.map (·.toList.map Array.size)

/-- The per-circuit record from the opened row sizes `[quotient, fixed, main, lookup]`. -/
def circsOf (active : Array Bool) (ld : Array Nat) (op : List (List (List Nat))) :
    List CircRec :=
  let act := activeIndices active
  let rowW (g : List (List Nat)) (i : Nat) : Nat := (g.getD i []).getD 0 0
  (List.range sys.circuits.size).map fun ci =>
    let a := active.getD ci false
    let pos := act.idxOf ci
    let fw := match sys.preprocessedIndices.getD ci none with
      | some slot => rowW (op.getD 1 []) slot
      | none => 0
    if a then
      { active := true, logDeg := ld.getD pos 0, mainW := rowW (op.getD 2 []) pos,
        stage2W := rowW (op.getD 3 []) pos, fixedW := fw,
        slices := rowW (op.getD 0 []) pos / 3 }
    else { active := false, logDeg := 0, mainW := 0, stage2W := 0, fixedW := fw, slices := 0 }

/-- The shifts of the query index read by each round. -/
def roundShifts (arities : List Nat) : List (Nat × Nat × Nat) :=
  (List.range arities.length).map fun i =>
    (cumLogArity arities i, cumLogArity arities (i + 1), arities.getD i 1)

/-- The rounds as the verifier checks them: codeword height and width, sibling row length. -/
def roundsOf (n : Nat) (arities : List Nat) : List (Nat × Nat × Nat) :=
  (List.range arities.length).map fun i =>
    (n - cumLogArity arities (i + 1), 2 ^ arities.getD i 1, 2 ^ arities.getD i 1 - 1)

end Common

/-! ## The real record -/

section Real

/-- The real run: the claims at the verifier's `ζ` and the query indices of the transcript. -/
def realRun (k : ZkKey) (sys : System Goldilocks Digest) (cs : Array (Array Goldilocks))
    (p : ZkShardProof) : Array (CommitmentOpening GoldilocksExt3 Digest) × Array Nat :=
  let chal := zkChallengerOf .v6ZkSingle keyedBlake3
  let lc := lookupChallenges chal (chal.observeAll (v6ZkSingleInit k) (firstMessage sys p cs))
  let ch := mainChallenges chal lc.2.2 p
  let claims := openingClaimsZk sys p ch.zeta
  let sh := claimShape claims
  let tc := transcriptFromTensorMulti chal ch.state sys.fri sh (scheduleOfShape sys.fri sh)
    (claimValues claims) p.openingProof
  (claims, tc.indices)

/-- **The record of a decoded key, claims and proof.** -/
def realRecOf (k : ZkKey) (sys : System Goldilocks Digest) (cs : Array (Array Goldilocks))
    (p : ZkShardProof) : ShapeRec :=
  let run := realRun k sys cs p
  let claims := run.1
  let idx := run.2
  let fp := p.openingProof
  let sh := claimShape claims
  let lb := sys.fri.logBlowup
  let n := (activeIndices p.active).length
  let ar := scheduleOfShape sys.fri sh
  let lm := logMaxOf lb sh
  let op := [sizes3 p.quotientOpened, sizes3 p.preprocessedOpened, sizes3 p.stage1Opened,
    sizes3 p.stage2Opened]
  { circuits := circsOf sys p.active p.logDegrees op
    randW := ((p.quotientOpened.getD n #[]).getD 0 #[]).size
    masks := if 1 < n then ((p.stage2Opened.getD n #[]).getD 0 #[]).size / 3 else 0
    accs := p.intermediateAccumulators.size
    opened := op
    claims := shapeTriples sh
    dims := fp.inputOpenings.toList.zipIdx.map fun (o, b) =>
      ((o.openedValues.getD 0 #[]).toList.zipIdx.map fun (row, j) =>
        (((sh.getD b []).map (·.logDegree)).getD j 0 + lb, row.size))
    logMax := lm
    schedule := fp.commitPhaseOpenings.toList.map (·.logArity)
    finalLen := fp.finalPoly.size
    rounds := fp.commitPhaseOpenings.toList.zipIdx.map fun (o, i) =>
      (lm - cumLogArity ar (i + 1), 2 ^ o.logArity, (o.siblingValues.getD 0 #[]).size)
    rollIns := claimRollIns lb sh ar
    groups := claimGroups lb sh ar
    perPoint := perPointOf sh
    inputSalts := fp.inputOpenings.toList.map (·.openingProof.salts.toList.map Array.size)
    roundSalts := fp.commitPhaseOpenings.toList.map (·.openingProof.salts.toList.map Array.size)
    saltLen := match fp.inputOpenings[0]? with
      | some o => (((o.openingProof.salts.getD 0 #[]).getD 0 default).toBytes).size
      | none => 0
    powBits := (sys.fri.commitPowBits, sys.fri.queryPowBits)
    numQueries := idx.size
    tensor := (tensorNumChallenges (maxWidth sh), tensorNumChallenges (maxOpeningsPerHeight lb sh))
    absorb := [(firstMessage (EF := GoldilocksExt3) sys p cs).length,
        (secondMessage (F := Goldilocks) p).length, 1, (claimValues claims).size]
      ++ fp.commitPhaseCommits.toList.map (fun _ => 1)
      ++ [(finalMessageMulti (F := Goldilocks) (D := Digest) ar fp.finalPoly).length]
    inputShift := fp.inputOpenings.toList.zipIdx.map fun (_, b) =>
      lm - Merkle.maxLogHeight ((sh.getD b []).map fun m =>
        ({ width := m.width, logHeight := m.logDegree + lb } : Dimensions))
    roundShift := roundShifts ar }

/-- The record of key, claims and proof bytes, if they decode. -/
def realRec (vk claims proof : ByteArray) : Option ShapeRec := do
  let k ← decodeZkKey vk
  let sys ← k.toSystem
  let cs ← decodeClaims claims
  let p ← decodeZkSingle proof
  pure (realRecOf k sys cs p)

/-- The query indices of the real run. -/
def realIndices (vk claims proof : ByteArray) : Array Nat :=
  (do
    let k ← decodeZkKey vk
    let sys ← k.toSystem
    let cs ← decodeClaims claims
    let p ← decodeZkSingle proof
    pure (realRun k sys cs p).2).getD #[]

end Real

/-! ## The model record -/

section Model

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- `keyW`: the widest main and lookup trace of the active circuits. -/
def keyW : Nat :=
  ((List.range (nAct active)).map fun c =>
    (circAt sys active c).mainWidth + (circAt sys active c).stage2Width).foldr max 0

/-- `keyLvl`: the level of layer `h`. -/
def keyLvl (h : Nat) : Nat := lvlAt sys active ld h

/-- The circuits with a fixed trace (`preSlots`). -/
def preSlots : List Nat :=
  (List.range sys.circuits.size).filter fun ci => (sys.preprocessedIndices.getD ci none).isSome

/-- The row sizes of the opened fixed traces of the key (`keyPre`). -/
def preSizes : List (List Nat) :=
  (preSlots sys).map fun ci =>
    let pw := (sys.circuits.getD ci default).preprocessedWidth
    if (activeIndices active).idxOf ci < nAct active ∧ active.getD ci false = true then [pw, pw]
    else [pw]

/-- The row sizes of `zeroOpened n S P WR (keyCl pk) (keyPre pk fv ch)`, as
`[quotient, fixed, main, lookup]`. -/
def zeroSizes (S WR : Nat) : List (List (List Nat)) :=
  let n := nAct active
  let P := n - 1
  let mw (c : Nat) := (circAt sys active c).mainWidth
  let sw (c : Nat) := (circAt sys active c).stage2Width
  [(List.range n).map (fun _ => [S * 3]) ++ [[WR]],
    preSizes sys active,
    (List.range n).map fun c => [mw c, mw c],
    (List.range n).map (fun c => [sw c, sw c]) ++ (if 1 < n then [[P * 3]] else [])]

/-- Opened values of zeros of the sizes `sz`. -/
def zerosOf (sz : List (List Nat)) : Array (Array (Array GoldilocksExt3)) :=
  (sz.map fun g => (g.map fun k => Array.replicate k GoldilocksExt3.zero).toArray).toArray

/-- The model's shard proof at the reference run: the key's bitmap and log trace heights, the
opened values of `zeroSizes`, and nothing else (`shardWith pub refRun zeroRef emptyFri`). -/
def modelShard (S WR : Nat) : ZkShardProof :=
  let sz := zeroSizes sys active S WR
  { refShard active ld with
    quotientOpened := zerosOf (sz.getD 0 [])
    preprocessedOpened := zerosOf (sz.getD 1 [])
    stage1Opened := zerosOf (sz.getD 2 [])
    stage2Opened := zerosOf (sz.getD 3 []) }

/-- The model's claims: `claimsOfRun pub refRun zeroRef`. -/
def modelClaims (S WR : Nat) : Array (CommitmentOpening GoldilocksExt3 Digest) :=
  openingClaimsZk sys (modelShard sys active ld S WR) GoldilocksExt3.zero

/-- The widths of the rows of matrix `j` of input batch `b` of the honest content
(`honestVals`): the main columns, the lookup columns then the `3 P` mask columns, the `3 S` slice
coordinates then the `WR` randomizer columns. The fixed batch is the key's. -/
def honestWidth (S WR b j : Nat) : Nat :=
  let n := nAct active
  if b = 0 then (if j < n then (circAt sys active j).mainWidth else 0)
  else if b = 1 then
    (if j < n then (circAt sys active j).stage2Width else if j = n then (n - 1) * 3 else 0)
  else if b = 2 then (if j < n then S * 3 else if j = n then WR else 0)
  else 0

/-- The input batches of the model (`layBatch`), with the key's fixed batch from the claims. -/
def modelDims (S WR : Nat) : List (List (Nat × Nat)) :=
  let lb := sys.fri.logBlowup
  let sh := claimShape (modelClaims sys active ld S WR)
  (List.range sh.length).map fun b =>
    let ds := (logDegs sys active ld).getD b []
    if b < 3 then (List.range ds.length).map fun j => (ds.getD j 0 + lb,
      honestWidth sys active S WR b j)
    else (sh.getD b []).map fun m => (m.logDegree + lb, m.width)

/-- The circuits of layer `h`. -/
def inLayer (h : Nat) : Nat :=
  ((List.range (nAct active)).filter fun c => layOf active ld c == h).length

/-- **The reduced opening of the model's layer `h`** (`witW`, `rDeep`): columns at `ζ` and at
`g ζ`. -/
def layerCols (S WR h : Nat) : Nat × Nat :=
  let n := nAct active
  let R := (layers active ld).length - 1
  let nh := inLayer active ld h
  (nh * keyW sys active + nh * (S * 3) + (if h = R then (n - 1) * 3 else 0) +
      (if h = 0 then WR else 0),
    nh * keyW sys active)

/-- The model's roll-ins: after round `k < R` the layer `k + 1`, at level `keyLvl (k + 1)`;
nothing after the later rounds (`mrRescale` is zero past `R`). -/
def modelRollIns (S WR : Nat) : List (Nat × Nat × Nat) :=
  let ar := sched sys active ld
  let R := (layers active ld).length - 1
  (List.range (ar.length + 1)).map fun r =>
    if r ≤ R then (keyLvl sys active ld r, layerCols sys active ld S WR r)
    else (cumLogArity ar r, (0, 0))

/-- **The record of the model** at the key's system, bitmap and log trace heights, with `S`
slices, `WR` randomizer columns, `D` final coefficients, the claims `cs` and the query
indices `idx`. -/
def modelRecOf (S WR D : Nat) (cs : Array (Array Goldilocks)) (idx : Array Nat) : ShapeRec :=
  let lb := sys.fri.logBlowup
  let n := nAct active
  let P := n - 1
  let cl := modelClaims sys active ld S WR
  let sh := claimShape cl
  let ar := sched sys active ld
  let lm := logMax sys active ld
  let op := zeroSizes sys active S WR
  let dims := modelDims sys active ld S WR
  let p := modelShard sys active ld S WR
  { circuits := circsOf sys active ld op
    randW := WR
    masks := if 1 < n then P else 0
    accs := P
    opened := op
    claims := shapeTriples sh
    dims := dims
    logMax := lm
    schedule := ar
    finalLen := D
    rounds := roundsOf lm ar
    rollIns := modelRollIns sys active ld S WR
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
        1 + P, 1, (claimValues cl).size]
      ++ ar.map (fun _ => 1) ++ [D + ar.length]
    inputShift := dims.map fun ds => lm - (ds.map (·.1)).foldr max 0
    roundShift := roundShifts ar }

/-- The model's record for key and proof bytes: the key's system, the proof's bitmap and log
trace heights. -/
def modelRec (vk claims proof : ByteArray) (S WR D : Nat) (idx : Array Nat) :
    Option ShapeRec := do
  let k ← decodeZkKey vk
  let sys ← k.toSystem
  let cs ← decodeClaims claims
  let p ← decodeZkSingle proof
  pure (modelRecOf sys p.active p.logDegrees S WR D cs idx)

end Model

end Cryptix.CertiFRI.P3.ZkShapeOracle
