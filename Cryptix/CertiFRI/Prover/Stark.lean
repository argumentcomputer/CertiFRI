import Cryptix.CertiFRI.Stark.Verifier
import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.P3.VerifyBytes
import Cryptix.CertiFRI.P3.VerifyBytesZk
import Cryptix.CertiFRI.Prover.Fri

/-!
# Protocol `v7` & `v7-zk` STARK Prover & Canonical Bincode Wire Codec

Pure-Lean (`Init`-only, zero Mathlib, zero `partial`, zero FFI) end-to-end
STARK prover and canonical fail-closed wire encoder/decoder matching:

* `Cryptix.CertiFRI.Stark.verifyTensorMultiArity` (`v7` transparent single proof)
* `Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk` (`v7-zk` hiding single proof
  with degree-doubling blinding, telescoping quotient blinding, randomizer
  polynomial `R(X)`, and `64 B` leaf salts)
* `Cryptix.CertiFRI.P3.Wire` / `WireZk` / `VerifyBytes` / `VerifyBytesZk`
  bincode wire conventions, upgraded to Protocol `v7` (`F9 00 [0x00, 0x06]`) and
  `v7-zk` (`F9 02 [0x00, 0x06]`) with `GoldilocksExt5` (40 B), `Digest64` (64 B),
  and `Salt64` (64 B).
-/

namespace Cryptix.CertiFRI.Prover

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire (Decoder)
open Cryptix.Ntt.Goldilocks
open Cryptix.Merkle.Blake2b8Way

/-! ## Protocol `v7` & `v7-zk` Proof Type Aliases -/

/-- Transparent `v7` single STARK proof (`Goldilocks`, `GoldilocksExt5`, `Digest64`). -/
abbrev V7StarkProof : Type :=
  Stark.Proof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64)

/-- Hiding `v7-zk` single STARK proof (`64 B` salted hiding multi-proofs). -/
abbrev V7ZkStarkProof : Type :=
  Stark.Proof Goldilocks GoldilocksExt5 Digest64
    (HidingMultiProof Salt64 (PrunedPaths Digest64))
    (HidingMultiProof Salt64 (PrunedPaths Digest64))

/-- Transparent `v7` batch STARK proof. -/
abbrev V7StarkBatch : Type :=
  Stark.BatchProof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64)

/-- Hiding `v7-zk` batch STARK proof. -/
abbrev V7ZkStarkBatch : Type :=
  Stark.BatchProof Goldilocks GoldilocksExt5 Digest64
    (HidingMultiProof Salt64 (PrunedPaths Digest64))
    (HidingMultiProof Salt64 (PrunedPaths Digest64))

/-! ## LogUp Stage-2 Trace Witness Generation -/

/-- Evaluate all graph nodes on row `r` (`0 ≤ r < 2^k`) over the base field
(embedded in `GoldilocksExt5`) for lookup fingerprint calculation. -/
private def evalRowBaseForLogup (c : Circuit Goldilocks) (k r : Nat)
    (prepCols mainCols : Array (Array UInt64)) (publics : Array GoldilocksExt5) :
    Array GoldilocksExt5 :=
  let n := 1 <<< k
  let rNext := (r + 1) % n
  let rowAt (cols : Array (Array UInt64)) (idx : Nat) : Array GoldilocksExt5 :=
    cols.map fun col => GoldilocksExt5.embed (toGoldilocks (col.getD idx 0))
  let isFirst :=
    if r == 0 then GoldilocksExt5.embed (fieldOfNat n) else GoldilocksExt5.zero
  let isLast :=
    if r + 1 == n then
      GoldilocksExt5.embed (fieldOfNat n * TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)
    else GoldilocksExt5.zero
  let g := twoAdicGen k
  let gInv := twoAdicInvGen k
  let xr := glPow g r
  let isTrans := GoldilocksExt5.embed (toGoldilocks (glSub xr gInv))
  let view : RowValues GoldilocksExt5 :=
    { preprocessed := rowAt prepCols r
      preprocessedNext := rowAt prepCols rNext
      main := rowAt mainCols r
      mainNext := rowAt mainCols rNext
      stage2 := #[]
      stage2Next := #[]
      publics
      isFirstRow := isFirst
      isLastRow := isLast
      isTransition := isTrans }
  c.graph.sweep view

/-- Build the chained LogUp Stage-2 trace (`groups * 5` base-field columns of
length `2^k`) and outgoing accumulator `nextAcc` for circuit `c`, given
incoming accumulator `accIn`, lookup challenges `beta, gamma`, and trace columns
`(prepCols, mainCols)`.

Matches `Cryptix.CertiFRI.Stark.logupConstraintValues` identically (using
batched Montgomery inversion over all lookup messages). -/
def buildStage2Trace (c : Circuit Goldilocks) (k : Nat)
    (prepCols mainCols : Array (Array UInt64))
    (beta gamma accIn : GoldilocksExt5) : Option (Array (Array UInt64) × GoldilocksExt5) :=
  let n := 1 <<< k
  let groups := lookupGroups c.graph.lookups.size c.lookupGroupSize
  let gSize := max c.lookupGroupSize 1
  if c.graph.lookups.isEmpty then
    -- No lookups: 1 group, `acc' - acc = 0`, all-zero stage-2 columns, `nextAcc = accIn`.
    let zeroCol := Array.replicate n (0 : UInt64)
    let cols := Array.replicate (groups * 5) zeroCol
    some (cols, accIn)
  else
    let publics := lookupPublics (F := Goldilocks) beta gamma accIn accIn
    let numLookups := c.graph.lookups.size
    -- Sweep every row and collect all `(mult, denom)` pairs for batch inversion.
    let (mults, denoms, anyZero) := collectAll c k prepCols mainCols publics beta gamma
      numLookups n 0 #[] #[] false
    if anyZero then none
    else
      let invDenoms := ext5BatchInv denoms
      let (stage2Cols, totalDelta) :=
        accumulateTrace n groups gSize numLookups mults invDenoms
      some (stage2Cols, accIn.add totalDelta)
where
  evalLookupsOnRow (c : Circuit Goldilocks) (buf : Array GoldilocksExt5)
      (beta gamma : GoldilocksExt5) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5 → Bool →
      Array GoldilocksExt5 × Array GoldilocksExt5 × Bool
    | 0, _, ms, ds, az => (ms, ds, az)
    | rem + 1, lIdx, ms, ds, az =>
      match c.graph.lookups[lIdx]? with
      | none => evalLookupsOnRow c buf beta gamma rem (lIdx + 1) ms ds az
      | some lk =>
        let fp := lk.args.foldr (fun arg acc => acc.mul gamma |>.add (buf.getD arg 0))
          GoldilocksExt5.zero
        let denom := beta.add fp
        let mult := buf.getD lk.multiplicity 0
        evalLookupsOnRow c buf beta gamma rem (lIdx + 1)
          (ms.push mult) (ds.push denom) (az || denom == GoldilocksExt5.zero)
  collectAll (c : Circuit Goldilocks) (k : Nat) (prepCols mainCols : Array (Array UInt64))
      (publics : Array GoldilocksExt5) (beta gamma : GoldilocksExt5) (numLookups : Nat) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5 → Bool →
      Array GoldilocksExt5 × Array GoldilocksExt5 × Bool
    | 0, _, ms, ds, az => (ms, ds, az)
    | rem + 1, r, ms, ds, az =>
      let buf := evalRowBaseForLogup c k r prepCols mainCols publics
      let (ms', ds', az') := evalLookupsOnRow c buf beta gamma numLookups 0 ms ds az
      collectAll c k prepCols mainCols publics beta gamma numLookups rem (r + 1) ms' ds' az'
  writeExt5Col (cols : Array (Array UInt64)) (g r : Nat) (e : GoldilocksExt5) :
      Array (Array UInt64) :=
    let base := g * 5
    let cols := cols.setIfInBounds base ((cols.getD base #[]).setIfInBounds r e.c0.val)
    let cols := cols.setIfInBounds (base + 1) ((cols.getD (base + 1) #[]).setIfInBounds r e.c1.val)
    let cols := cols.setIfInBounds (base + 2) ((cols.getD (base + 2) #[]).setIfInBounds r e.c2.val)
    let cols := cols.setIfInBounds (base + 3) ((cols.getD (base + 3) #[]).setIfInBounds r e.c3.val)
    cols.setIfInBounds (base + 4) ((cols.getD (base + 4) #[]).setIfInBounds r e.c4.val)
  sumGroupTerms (mults invDenoms : Array GoldilocksExt5) (base : Nat) :
      Nat → Nat → GoldilocksExt5 → GoldilocksExt5
    | 0, _, acc => acc
    | rem + 1, off, acc =>
      let idx := base + off
      let term := (mults.getD idx GoldilocksExt5.zero).mul (invDenoms.getD idx GoldilocksExt5.zero)
      sumGroupTerms mults invDenoms base rem (off + 1) (acc.add term)
  groupLoop (r gSize numLookups : Nat) (mults invDenoms : Array GoldilocksExt5) :
      Nat → Nat → GoldilocksExt5 → Array (Array UInt64) → GoldilocksExt5 × Array (Array UInt64)
    | 0, _, running, cols => (running, cols)
    | rem + 1, g, running, cols =>
      let cols' := writeExt5Col cols g r running
      let start := g * gSize
      let count := min gSize (numLookups - start)
      let delta := sumGroupTerms mults invDenoms (r * numLookups + start) count 0 GoldilocksExt5.zero
      groupLoop r gSize numLookups mults invDenoms rem (g + 1) (running.add delta) cols'
  rowLoop (groups gSize numLookups : Nat) (mults invDenoms : Array GoldilocksExt5) :
      Nat → Nat → GoldilocksExt5 → Array (Array UInt64) → Array (Array UInt64) × GoldilocksExt5
    | 0, _, running, cols => (cols, running)
    | rem + 1, r, running, cols =>
      let (running', cols') :=
        groupLoop r gSize numLookups mults invDenoms groups 0 running cols
      rowLoop groups gSize numLookups mults invDenoms rem (r + 1) running' cols'
  accumulateTrace (n groups gSize numLookups : Nat)
      (mults invDenoms : Array GoldilocksExt5) : Array (Array UInt64) × GoldilocksExt5 :=
    let initCols := Array.replicate (groups * 5) (Array.replicate n (0 : UInt64))
    rowLoop groups gSize numLookups mults invDenoms n 0 GoldilocksExt5.zero initCols

/-! ## Quotient Polynomial Evaluation, Chunking & Telescoping ZK Blinding -/

/-- Compute the quotient polynomial `Q(X) = C(X) / (X^N - 1)` for circuit `c` on
the coset `COSET_SHIFT · ⟨ω_{k + logQ}⟩` (where `2^logQ = numChunks`), using
zero-extra-NTT cyclic shift by `numChunks` for next-row evaluations!

Returns `numChunks` arrays of length `N = 2^k` in `GoldilocksExt5`
(`Q(X) = ∑_{i < numChunks} X^{i·N} · chunk_i(X)`). -/
def computeQuotientChunks (c : Circuit Goldilocks) (k numChunks : Nat)
    (prepCoeffs mainCoeffs stage2Coeffs : Array (Array UInt64))
    (beta gamma accIn accOut alpha : GoldilocksExt5) : Array (Array GoldilocksExt5) :=
  let n := 1 <<< k
  let logQ := Nat.log2 numChunks
  let logDom := k + logQ
  let domSize := 1 <<< logDom
  let evalNatural (cols : Array (Array UInt64)) : Array (Array UInt64) :=
    cols.map fun cs => cosetLdeFromCoeffsNatural cs logDom COSET_SHIFT
  let prepEvals := evalNatural prepCoeffs
  let mainEvals := evalNatural mainCoeffs
  let s2Evals := evalNatural stage2Coeffs
  let publics := lookupPublics (F := Goldilocks) beta gamma accIn accOut
  let lastRowVal : Goldilocks :=
    fieldOfNat n * TwoAdicOps.twoAdicGenerator (F := Goldilocks) k
  let invLastRow := lastRowVal.inv
  let deltaScaled : Array GoldilocksExt5 := Array.ofFn (n := 5) fun j =>
    (publics.getD (15 + j.val) 0 - publics.getD (10 + j.val) 0) * GoldilocksExt5.embed invLastRow
  let ωPows := powersU64 (twoAdicGen logDom) domSize
  let qEvals := evalCoset c k domSize numChunks prepEvals mainEvals s2Evals
    publics deltaScaled alpha ωPows domSize 0 (Array.mkEmpty domSize)
  let qCoeffs := ext5CosetIntt qEvals logDom COSET_SHIFT
  Array.ofFn (n := numChunks) fun i =>
    qCoeffs.extract (i.val * n) ((i.val + 1) * n)
where
  readRowAt (evals : Array (Array UInt64)) (j : Nat) : Array GoldilocksExt5 :=
    evals.map fun col => GoldilocksExt5.embed (toGoldilocks (col.getD j 0))
  evalCoset (c : Circuit Goldilocks) (k domSize stepNext : Nat)
      (prepEvals mainEvals s2Evals : Array (Array UInt64))
      (publics deltaScaled : Array GoldilocksExt5) (alpha : GoldilocksExt5)
      (ωPows : Array UInt64) :
      Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, out => out
    | rem + 1, j, out =>
      let jNext := (j + stepNext) % domSize
      let x := GoldilocksExt5.embed (toGoldilocks (glMul COSET_SHIFT (ωPows.getD j 0)))
      let sels := selectorsAt (F := Goldilocks) k x
      let view : RowValues GoldilocksExt5 :=
        { preprocessed := readRowAt prepEvals j
          preprocessedNext := readRowAt prepEvals jNext
          main := readRowAt mainEvals j
          mainNext := readRowAt mainEvals jNext
          stage2 := readRowAt s2Evals j
          stage2Next := readRowAt s2Evals jNext
          publics
          isFirstRow := sels.isFirstRow
          isLastRow := sels.isLastRow
          isTransition := sels.isTransition }
      let buf := c.graph.sweep view
      let vals := c.graph.constraintValues buf
        ++ logupConstraintValues Goldilocks c.graph.lookups buf view.stage2 view.stage2Next
            publics deltaScaled sels.isLastRow c.lookupGroupSize
      let comp := vals.foldl (fun folded v => folded.mul alpha |>.add v) GoldilocksExt5.zero
      let qVal := comp.mul sels.invVanishing
      evalCoset c k domSize stepNext prepEvals mainEvals s2Evals publics deltaScaled alpha
        ωPows rem (j + 1) (out.push qVal)

/-- Flatten `numChunks` `GoldilocksExt5` polynomial chunks (each of length `degLen`)
into `numChunks * 5` base-field column coefficient arrays (coordinate order `c0..c4`). -/
private def flattenExt5Chunks (chunks : Array (Array GoldilocksExt5)) (degLen : Nat) :
    Array (Array UInt64) :=
  chunks.foldl (fun acc ch =>
    let c0 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c0.val
    let c1 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c1.val
    let c2 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c2.val
    let c3 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c3.val
    let c4 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c4.val
    ((((acc.push c0).push c1).push c2).push c3).push c4) #[]

/-- Apply telescoping ZK blinding to `numChunks` quotient chunks of length `N = 2^k`:
`c_i'(X) = c_i(X) + (if i + 1 < numChunks then X^N · r_i(X) else 0) - (if i > 0 then r_{i-1}(X) else 0)`,
producing `numChunks` chunks of length `2N` (`logDegree = k + 1`) whose
reassembled polynomial `∑ X^{i·N} c_i'(X)` equals `∑ X^{i·N} c_i(X)` identically! -/
private def blindQuotientChunksZk (chunks : Array (Array GoldilocksExt5)) (k : Nat)
    (rng : Csprng) : Csprng × Array (Array GoldilocksExt5) :=
  let n := 1 <<< k
  let m := chunks.size
  let (rng', masks) := drawMasks (m - 1) n rng #[]
  let blinded := Array.ofFn (n := m) fun i =>
    let ci := chunks[i]
    let hiMask := if i.val + 1 < m then some (masks.getD i.val #[]) else none
    let loMask := if 0 < i.val then some (masks.getD (i.val - 1) #[]) else none
    let loPart : Array GoldilocksExt5 := Array.ofFn (n := n) fun j =>
      let v := ci.getD j.val GoldilocksExt5.zero
      match loMask with
      | some lm => v.sub (lm.getD j.val GoldilocksExt5.zero)
      | none => v
    let hiPart : Array GoldilocksExt5 := Array.ofFn (n := n) fun j =>
      match hiMask with
      | some hm => hm.getD j.val GoldilocksExt5.zero
      | none => GoldilocksExt5.zero
    loPart ++ hiPart
  (rng', blinded)
where
  drawOneMask : Nat → Csprng → Array GoldilocksExt5 → Csprng × Array GoldilocksExt5
    | 0, r, acc => (r, acc)
    | rem + 1, r, acc =>
      let (r', e) := r.nextExt5
      drawOneMask rem r' (acc.push e)
  drawMasks : Nat → Nat → Csprng → Array (Array GoldilocksExt5) →
      Csprng × Array (Array GoldilocksExt5)
    | 0, _, r, acc => (r, acc)
    | rem + 1, n, r, acc =>
      let (r', mask) := drawOneMask n r (Array.mkEmpty n)
      drawMasks rem n r' (acc.push mask)

/-! ## Single-Circuit & Multi-Circuit Transparent `v7` STARK Prover -/

/-- **Pure-Lean Protocol `v7` (transparent) STARK prover:**
Generates a complete multi-arity `V7StarkProof` over `Goldilocks` / `GoldilocksExt5` /
`BLAKE2b-512` (`Digest64`) accepted directly by
`Cryptix.CertiFRI.Stark.verifyTensorMultiArity v7InputMmcs v7FriMmcs v7Challenger init sys claims`!

`activeTraces[pos]` is `(logDegree, mainCols)` for the `pos`-th active circuit
(in `activeIndices active` order). `prepBatch` is `some batch` when
`sys.preprocessedCommit.isSome`. -/
def proveStarkV7 (sys : System Goldilocks Digest64) (init : V7ProverTranscript)
    (active : Array Bool) (activeTraces : Array (Nat × Array (Array UInt64)))
    (prepBatch : Option CommittedPolyBatch) (claims : Array (Array Goldilocks))
    (maxPowIters : Nat := 1 <<< 20) : Option V7StarkProof := do
  let act := activeIndices active
  if active.size != sys.circuits.size || act.isEmpty || activeTraces.size != act.length then
    none
  let logDegrees := activeTraces.map (·.1)
  -- 1. Commit Stage 1 (main traces)
  let stage1Batch := commitTraceBatchTransparent sys.fri.logBlowup activeTraces
  -- 2. Observe preamble (`firstMessage`) and squeeze lookup challenges `(β, γ)`
  let dummyFri : V7FriProof :=
    { commitPhaseCommits := #[], commitPowWitnesses := #[], inputOpenings := #[],
      commitPhaseOpenings := #[], finalPoly := #[], queryPowWitness := Goldilocks.zero }
  let stub : V7StarkProof :=
    { active, stage1Commit := stage1Batch.root, stage2Commit := default,
      quotientCommit := default, intermediateAccumulators := #[], logDegrees,
      quotientOpened := #[], preprocessedOpened := #[], stage1Opened := #[],
      stage2Opened := #[], openingProof := dummyFri }
  let st1 := v7Challenger.observeAll init (Stark.firstMessage sys stub claims)
  let (beta, gamma, st2) := Stark.lookupChallenges v7Challenger st1
  let (accOk, acc0) := Stark.claimsAccumulator beta gamma claims
  if !accOk then none
  -- 3. Build & commit Stage 2 (LogUp traces)
  let (s2Traces, interAccs) ← buildAllStage2 sys act activeTraces prepBatch beta gamma acc0
  let stage2Batch := commitTraceBatchTransparent sys.fri.logBlowup s2Traces
  -- 4. Absorb `secondMessage` and squeeze `α`
  let st3 := v7Challenger.observeAll st2
    (.digest stage2Batch.root :: interAccs.toList.map .ext)
  let (alpha, st4) := v7Challenger.sampleExt st3
  -- 5. Compute & commit quotient polynomials
  let qSpecs := buildAllQuotients sys act activeTraces stage1Batch stage2Batch prepBatch
    beta gamma acc0 interAccs alpha
  let quotientBatch := commitCoeffsBatchTransparent sys.fri.logBlowup qSpecs
  -- 6. Absorb `quotientCommit` and squeeze OOD point `ζ`
  let st5 := v7Challenger.observe st4 (.digest quotientBatch.root)
  let (zeta, st6) := v7Challenger.sampleExt st5
  if zeta == GoldilocksExt5.zero then none
  -- 7. Evaluate OOD openings
  let stage1Opened : Array (Array (Array GoldilocksExt5)) :=
    Array.ofFn (n := act.length) fun pos =>
      let k := logDegrees.getD pos.val 0
      let pm := stage1Batch.polys.getD pos.val
        { logDegree := k, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
      #[pm.evalAt zeta, pm.evalAt (Stark.nextPoint (F := Goldilocks) k zeta)]
  let stage2Opened : Array (Array (Array GoldilocksExt5)) :=
    Array.ofFn (n := act.length) fun pos =>
      let k := logDegrees.getD pos.val 0
      let pm := stage2Batch.polys.getD pos.val
        { logDegree := k, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
      #[pm.evalAt zeta, pm.evalAt (Stark.nextPoint (F := Goldilocks) k zeta)]
  let quotientOpened : Array (Array (Array GoldilocksExt5)) :=
    Array.ofFn (n := act.length) fun pos =>
      let pm := quotientBatch.polys.getD pos.val
        { logDegree := 0, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
      #[pm.evalAt zeta]
  let preprocessedOpened : Array (Array (Array GoldilocksExt5)) :=
    match prepBatch with
    | none => #[]
    | some pb =>
      ((List.range sys.circuits.size).filterMap fun ci =>
        match sys.preprocessedIndices.getD ci none with
        | none => none
        | some slot =>
          let pm := pb.polys.getD slot
            { logDegree := 0, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
          match act.idxOf? ci with
          | some pos =>
            let k := logDegrees.getD pos 0
            some #[pm.evalAt zeta, pm.evalAt (Stark.nextPoint (F := Goldilocks) k zeta)]
          | none =>
            some #[pm.evalAt zeta]).toArray
  let partialProof : V7StarkProof :=
    { active
      stage1Commit := stage1Batch.root
      stage2Commit := stage2Batch.root
      quotientCommit := quotientBatch.root
      intermediateAccumulators := interAccs
      logDegrees
      quotientOpened
      preprocessedOpened
      stage1Opened
      stage2Opened
      openingProof := dummyFri }
  -- 8. Run embedded multi-arity FRI opening proof
  let batches : Array CommittedPolyBatch :=
    #[stage1Batch, stage2Batch, quotientBatch] ++
      (match prepBatch with | some pb => #[pb] | none => #[])
  let openClaims := Stark.openingClaims sys partialProof zeta
  let friProof ← proveFriFromTensorV7 sys.fri batches openClaims st6 maxPowIters
  some { partialProof with openingProof := friProof }
where
  buildAllStage2Go (sys : System Goldilocks Digest64)
      (activeTraces : Array (Nat × Array (Array UInt64))) (prepBatch : Option CommittedPolyBatch)
      (beta gamma : GoldilocksExt5) :
      List Nat → Nat → GoldilocksExt5 →
      Array (Nat × Array (Array UInt64)) → Array GoldilocksExt5 →
      Option (Array (Nat × Array (Array UInt64)) × Array GoldilocksExt5)
    | [], _, _, s2Acc, accs => some (s2Acc, accs)
    | ci :: rest, pos, accCur, s2Acc, accs => do
      let c := sys.circuits.getD ci default
      let (k, mainCols) := activeTraces.getD pos (0, #[])
      let prepCols : Array (Array UInt64) :=
        match prepBatch, sys.preprocessedIndices.getD ci none with
        | some pb, some slot =>
          let pm := pb.polys.getD slot default
          pm.colCoeffs.map fun cs => nttInPlace cs k
        | _, _ => #[]
      let (s2Cols, accNext) ← buildStage2Trace c k prepCols mainCols beta gamma accCur
      buildAllStage2Go sys activeTraces prepBatch beta gamma rest (pos + 1) accNext
        (s2Acc.push (k, s2Cols)) (accs.push accNext)
  buildAllStage2 (sys : System Goldilocks Digest64) (act : List Nat)
      (activeTraces : Array (Nat × Array (Array UInt64))) (prepBatch : Option CommittedPolyBatch)
      (beta gamma acc0 : GoldilocksExt5) :
      Option (Array (Nat × Array (Array UInt64)) × Array GoldilocksExt5) :=
    buildAllStage2Go sys activeTraces prepBatch beta gamma act 0 acc0 #[] #[]
  buildAllQuotients (sys : System Goldilocks Digest64) (act : List Nat)
      (activeTraces : Array (Nat × Array (Array UInt64)))
      (stage1Batch stage2Batch : CommittedPolyBatch) (prepBatch : Option CommittedPolyBatch)
      (beta gamma acc0 : GoldilocksExt5) (interAccs : Array GoldilocksExt5)
      (alpha : GoldilocksExt5) : Array (Nat × Array (Array UInt64)) :=
    (act.zipIdx.map fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      let k := (activeTraces.getD pos (0, #[])).1
      let mainCoeffs := (stage1Batch.polys.getD pos default).colCoeffs
      let s2Coeffs := (stage2Batch.polys.getD pos default).colCoeffs
      let prepCoeffs : Array (Array UInt64) :=
        match prepBatch, sys.preprocessedIndices.getD ci none with
        | some pb, some slot => (pb.polys.getD slot default).colCoeffs
        | _, _ => #[]
      let accIn := if pos == 0 then acc0 else interAccs.getD (pos - 1) GoldilocksExt5.zero
      let accOut := interAccs.getD pos GoldilocksExt5.zero
      let chunks := computeQuotientChunks c k c.quotientDegree prepCoeffs mainCoeffs s2Coeffs
        beta gamma accIn accOut alpha
      (k, flattenExt5Chunks chunks (1 <<< k))).toArray

/-! ## Single-Circuit Hiding `v7-zk` STARK Prover (`64 B` Salted, Blinded, Randomizer) -/

/-- **Pure-Lean Protocol `v7-zk` (hiding) STARK prover** for single-active-circuit
systems (covering all EP-1 / outer circuits with degree-doubled witness blinding,
`2 * q_zk` telescoping-blinded quotient chunks, `hp.randomizerWidth` randomizer
matrix `R(X)`, and `64 B` keyed leaf salts):

Emits `(rng', proof)` accepted directly by
`Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk hp v7ZkInputMmcs v7ZkFriMmcs v7Challenger init sys claims`! -/
def proveStarkV7Zk (hp : HidingParams) (sys : System Goldilocks Digest64)
    (init : V7ProverTranscript) (active : Array Bool)
    (activeTraces : Array (Nat × Array (Array UInt64)))
    (prepBatch : Option CommittedPolyBatch) (claims : Array (Array Goldilocks))
    (rng : Csprng) (maxPowIters : Nat := 1 <<< 20) : Option (Csprng × V7ZkStarkProof) := do
  let act := activeIndices active
  if active.size != sys.circuits.size || act.length != 1 || activeTraces.size != 1 then
    none
  let ci := act.getD 0 0
  let c := sys.circuits.getD ci default
  let (k, mainCols) := activeTraces.getD 0 (0, #[])
  let logDegrees := #[k]
  -- 1. Commit Stage 1 with degree-doubling blinding `T(X) = T0(X) + (X^N - 1) B(X)` & 64 B salts
  let (rng1, stage1Batch) := commitTraceBatchZk sys.fri.logBlowup rng activeTraces
  -- 2. Observe preamble and squeeze `(β, γ)`
  let dummyFri : V7ZkFriProof :=
    { commitPhaseCommits := #[], commitPowWitnesses := #[], inputOpenings := #[],
      commitPhaseOpenings := #[], finalPoly := #[], queryPowWitness := Goldilocks.zero }
  let stub : V7ZkStarkProof :=
    { active, stage1Commit := stage1Batch.root, stage2Commit := default,
      quotientCommit := default, intermediateAccumulators := #[], logDegrees,
      quotientOpened := #[], preprocessedOpened := #[], stage1Opened := #[],
      stage2Opened := #[], openingProof := dummyFri }
  let st1 := v7Challenger.observeAll init (Stark.firstMessage sys stub claims)
  let (beta, gamma, st2) := Stark.lookupChallenges v7Challenger st1
  let (accOk, acc0) := Stark.claimsAccumulator beta gamma claims
  if !accOk then none
  -- 3. Build Stage 2 trace & commit with ZK blinding & 64 B salts
  let prepCols : Array (Array UInt64) :=
    match prepBatch, sys.preprocessedIndices.getD ci none with
    | some pb, some slot =>
      let pm := pb.polys.getD slot
        { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
      pm.colCoeffs.map fun cs => nttInPlace (cs.extract 0 (1 <<< k)) k
    | _, _ => #[]
  let (s2Cols, accOut) ← buildStage2Trace c k prepCols mainCols beta gamma acc0
  let interAccs := #[accOut]
  let (rng2, stage2Batch) := commitTraceBatchZk sys.fri.logBlowup rng1 #[(k, s2Cols)]
  -- 4. Absorb `secondMessage` and squeeze `α`
  let st3 := v7Challenger.observeAll st2
    (.digest stage2Batch.root :: interAccs.toList.map .ext)
  let (alpha, st4) := v7Challenger.sampleExt st3
  -- 5. Compute `2 * q_zk` quotient chunks on blinded polynomials, apply telescoping blinding,
  --    append `hp.randomizerWidth` randomizer polynomial `R(X)` at `logDegree = k + 1`, commit!
  let mainCoeffs := (stage1Batch.polys.getD 0
    { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }).colCoeffs
  let s2Coeffs := (stage2Batch.polys.getD 0
    { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }).colCoeffs
  let prepCoeffs : Array (Array UInt64) :=
    match prepBatch, sys.preprocessedIndices.getD ci none with
    | some pb, some slot =>
      (pb.polys.getD slot
        { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }).colCoeffs
    | _, _ => #[]
  let rawChunks := computeQuotientChunks c k c.zkSlices prepCoeffs mainCoeffs s2Coeffs
    beta gamma acc0 accOut alpha
  let (rng3, blindedChunks) := blindQuotientChunksZk rawChunks k rng2
  let qFlatCols := flattenExt5Chunks blindedChunks (1 <<< (k + 1))
  let (rng4, randCols) := drawRandCols hp.randomizerWidth (1 <<< (k + 1)) rng3 #[]
  let (rng5, qSaltSeed) := rng4.nextSeed32
  let quotientBatch := commitCoeffsBatchZk sys.fri.logBlowup qSaltSeed
    #[(k + 1, qFlatCols), (k + 1, randCols)]
  -- 6. Absorb `quotientCommit` and squeeze `ζ`
  let st5 := v7Challenger.observe st4 (.digest quotientBatch.root)
  let (zeta, st6) := v7Challenger.sampleExt st5
  if zeta == GoldilocksExt5.zero then none
  -- 7. Evaluate OOD openings
  let nextZeta := Stark.nextPoint (F := Goldilocks) k zeta
  let pm1 := stage1Batch.polys.getD 0
    { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
  let pm2 := stage2Batch.polys.getD 0
    { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
  let pmQ := quotientBatch.polys.getD 0
    { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
  let pmR := quotientBatch.polys.getD 1
    { logDegree := k + 1, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
  let stage1Opened := #[#[pm1.evalAt zeta, pm1.evalAt nextZeta]]
  let stage2Opened := #[#[pm2.evalAt zeta, pm2.evalAt nextZeta]]
  let quotientOpened := #[#[pmQ.evalAt zeta], #[pmR.evalAt zeta]]
  let preprocessedOpened : Array (Array (Array GoldilocksExt5)) :=
    match prepBatch with
    | none => #[]
    | some pb =>
      ((List.range sys.circuits.size).filterMap fun cIdx =>
        match sys.preprocessedIndices.getD cIdx none with
        | none => none
        | some slot =>
          let pm := pb.polys.getD slot
            { logDegree := 0, colCoeffs := #[], lde := { logHeight := 0, width := 0, data := #[] } }
          if cIdx == ci then some #[pm.evalAt zeta, pm.evalAt nextZeta]
          else some #[pm.evalAt zeta]).toArray
  let partialProof : V7ZkStarkProof :=
    { active
      stage1Commit := stage1Batch.root
      stage2Commit := stage2Batch.root
      quotientCommit := quotientBatch.root
      intermediateAccumulators := interAccs
      logDegrees
      quotientOpened
      preprocessedOpened
      stage1Opened
      stage2Opened
      openingProof := dummyFri }
  -- 8. Run embedded hiding multi-arity FRI opening proof
  let batches : Array CommittedPolyBatch :=
    #[stage1Batch, stage2Batch, quotientBatch] ++
      (match prepBatch with | some pb => #[pb] | none => #[])
  let openClaims := Stark.openingClaimsZk sys partialProof zeta
  let (rng6, friProof) ← proveFriFromTensorV7Zk sys.fri batches openClaims st6 rng5 maxPowIters
  some (rng6, { partialProof with openingProof := friProof })
where
  drawRandCols : Nat → Nat → Csprng → Array (Array UInt64) → Csprng × Array (Array UInt64)
    | 0, _, r, acc => (r, acc)
    | rem + 1, len, r, acc =>
      let (r', col) := r.nextGoldilocksArray len
      drawRandCols rem len r' (acc.push col)

/-! ## Canonical Protocol `v7` / `v7-zk` Bincode Wire Encoder & Fail-Closed Decoder

Follows the exact bincode layout of `Cryptix.CertiFRI.P3.Wire` & `WireZk`
(`encU8`, `encU64`, `encVec`, `encCap1`, `encPreprocessedRound`,
`encFriProofWith`, `encShardProofWith`, `encBatchWith`) with:
* `F9 00 00 06` (`v7` transparent `Ix 0.6.0` header)
* `F9 02 00 06` (`v7-zk` hiding `Ix 0.6.0` header)
* `GoldilocksExt5` (`5 × u64 = 40 B`), `Digest64` (`8 × u64 = 64 B`), `Salt64` (`64 B`).
-/

/-- Canonical `Ix 0.6.0` transparent `v7` FRI/STARK envelope header `[0xF9, 0x00, 0x00, 0x06]`. -/
def v7TransparentHeader : ByteArray := ⟨#[0xF9, 0x00, 0x00, 0x06]⟩

/-- Canonical `Ix 0.6.0` hiding `v7-zk` FRI/STARK envelope header `[0xF9, 0x02, 0x00, 0x06]`. -/
def v7ZkHeader : ByteArray := ⟨#[0xF9, 0x02, 0x00, 0x06]⟩

namespace WireV7

open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder

/-! ### Encoders (`ByteArray`-accumulating, `IxCC`-friendly) -/

@[inline] def putU8 (bs : ByteArray) (n : Nat) : ByteArray :=
  bs.push (n &&& 0xFF).toUInt8

@[inline] def putBool (bs : ByteArray) (b : Bool) : ByteArray :=
  bs.push (if b then 1 else 0)

@[inline] def putU64 (bs : ByteArray) (n : Nat) : ByteArray :=
  pushU64LE bs n.toUInt64

@[inline] def putFelt (bs : ByteArray) (a : Goldilocks) : ByteArray :=
  Goldilocks.pushBytes bs a

@[inline] def putExt5 (bs : ByteArray) (e : GoldilocksExt5) : ByteArray :=
  GoldilocksExt5.pushBytes bs e

@[inline] def putDigest64 (bs : ByteArray) (d : Digest64) : ByteArray :=
  pushDigest64 bs d

@[inline] def putCap1 (bs : ByteArray) (d : Digest64) : ByteArray :=
  putDigest64 (putU64 bs 1) d

@[inline] def putSalt64 (bs : ByteArray) (s : Salt64) : ByteArray :=
  Salt64.pushBytes bs s

def putVec {α : Type} (putElem : ByteArray → α → ByteArray) (bs : ByteArray) (xs : Array α) :
    ByteArray :=
  xs.foldl putElem (putU64 bs xs.size)

def putPrunedPaths64 (bs : ByteArray) (p : PrunedPaths Digest64) : ByteArray :=
  putVec putDigest64 bs p.siblingHashes

def putHidingPaths64 (bs : ByteArray) (h : HidingMultiProof Salt64 (PrunedPaths Digest64)) :
    ByteArray :=
  putPrunedPaths64 (putVec (putVec putSalt64) bs h.salts) h.pruned

def putBatchOpeningWith {P : Type} (putProof : ByteArray → P → ByteArray) (bs : ByteArray)
    (o : BatchOpening Goldilocks P) : ByteArray :=
  putProof (putVec (putVec (putVec putFelt)) bs o.openedValues) o.openingProof

def putCommitPhaseStepWith {P : Type} (putProof : ByteArray → P → ByteArray) (bs : ByteArray)
    (s : CommitPhaseStep GoldilocksExt5 P) : ByteArray :=
  let bs := putU8 bs s.logArity
  let bs := putVec (putVec putExt5) bs s.siblingValues
  putProof bs s.openingProof

def putFriProofWith {P : Type} (putProof : ByteArray → P → ByteArray) (bs : ByteArray)
    (f : FriProof Goldilocks GoldilocksExt5 Digest64 P P) : ByteArray :=
  let bs := putVec putCap1 bs f.commitPhaseCommits
  let bs := putVec putFelt bs f.commitPowWitnesses
  let bs := putVec (putBatchOpeningWith putProof) bs f.inputOpenings
  let bs := putVec (putCommitPhaseStepWith putProof) bs f.commitPhaseOpenings
  let bs := putVec putExt5 bs f.finalPoly
  putFelt bs f.queryPowWitness

def putOpenedRound5 (bs : ByteArray) (r : Array (Array (Array GoldilocksExt5))) : ByteArray :=
  putVec (putVec (putVec putExt5)) bs r

def putPreprocessedRound5 (bs : ByteArray) (r : Array (Array (Array GoldilocksExt5))) : ByteArray :=
  if r.isEmpty then putU8 bs 0
  else putOpenedRound5 (putU8 bs 1) r

def putShardProofWith {P : Type} (putProof : ByteArray → P → ByteArray) (bs : ByteArray)
    (p : Stark.Proof Goldilocks GoldilocksExt5 Digest64 P P) : ByteArray :=
  let bs := putVec putBool bs p.active
  let bs := putCap1 bs p.stage1Commit
  let bs := putCap1 bs p.stage2Commit
  let bs := putCap1 bs p.quotientCommit
  let bs := putVec putExt5 bs p.intermediateAccumulators
  let bs := putVec putU8 bs p.logDegrees
  let bs := putFriProofWith putProof bs p.openingProof
  let bs := putOpenedRound5 bs p.quotientOpened
  let bs := putPreprocessedRound5 bs p.preprocessedOpened
  let bs := putOpenedRound5 bs p.stage1Opened
  putOpenedRound5 bs p.stage2Opened

def putShardHeader64 (bs : ByteArray) (h : ShardHeader Goldilocks Digest64) : ByteArray :=
  let bs := putVec putBool bs h.active
  let bs := putCap1 bs h.stage1Commit
  let bs := putVec putU8 bs h.logDegrees
  putVec (putVec putFelt) bs h.claims

def putBatchMessage (bs : ByteArray) (m : BatchMessage Goldilocks) : ByteArray :=
  putFelt (putVec putFelt bs m.args) m.multiplicity

def putBatchWith {P : Type} (putProof : ByteArray → P → ByteArray) (bs : ByteArray)
    (b : Stark.BatchProof Goldilocks GoldilocksExt5 Digest64 P P) : ByteArray :=
  let bs := putVec putShardHeader64 bs b.preamble.headers
  let bs := putVec putBatchMessage bs b.preamble.messages
  putVec (putShardProofWith putProof) bs b.proofs

/-! ### Fail-Closed Decoders -/

def readHeader (expected : ByteArray) : Decoder Unit := fun bs =>
  let expList := expected.data.toList
  if bs.take expList.length == expList then
    some ((), bs.drop expList.length)
  else none

def ext5 : Decoder GoldilocksExt5 := do
  let c0 ← felt
  let c1 ← felt
  let c2 ← felt
  let c3 ← felt
  let c4 ← felt
  pure ⟨c0, c1, c2, c3, c4⟩

def digest64 : Decoder Digest64 := do
  let w0 ← u64
  let w1 ← u64
  let w2 ← u64
  let w3 ← u64
  let w4 ← u64
  let w5 ← u64
  let w6 ← u64
  let w7 ← u64
  pure ⟨UInt64.ofNat w0, UInt64.ofNat w1, UInt64.ofNat w2, UInt64.ofNat w3,
    UInt64.ofNat w4, UInt64.ofNat w5, UInt64.ofNat w6, UInt64.ofNat w7⟩

def cap1_64 : Decoder Digest64 := do
  let len ← u64
  ensure (len == 1)
  digest64

def salt64 : Decoder Salt64 := do
  let d ← digest64
  pure ⟨d⟩

def prunedPaths64 : Decoder (PrunedPaths Digest64) := do
  let hs ← vec digest64
  pure { siblingHashes := hs }

def hidingPaths64 : Decoder (HidingMultiProof Salt64 (PrunedPaths Digest64)) := do
  let salts ← vec (vec salt64)
  let pruned ← prunedPaths64
  pure { salts, pruned }

def batchOpening64With {P : Type} (proof : Decoder P) : Decoder (BatchOpening Goldilocks P) := do
  let openedValues ← vec (vec (vec felt))
  let openingProof ← proof
  pure { openedValues, openingProof }

def commitPhaseStep64With {P : Type} (proof : Decoder P) :
    Decoder (CommitPhaseStep GoldilocksExt5 P) := do
  let logArity ← u8
  let siblingValues ← vec (vec ext5)
  let openingProof ← proof
  pure { logArity, siblingValues, openingProof }

def friProof64With {P : Type} (proof : Decoder P) :
    Decoder (FriProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let commitPhaseCommits ← vec cap1_64
  let commitPowWitnesses ← vec felt
  let inputOpenings ← vec (batchOpening64With proof)
  let commitPhaseOpenings ← vec (commitPhaseStep64With proof)
  let finalPoly ← vec ext5
  let queryPowWitness ← felt
  pure ⟨commitPhaseCommits, commitPowWitnesses, inputOpenings, commitPhaseOpenings,
    finalPoly, queryPowWitness⟩

def openedRound5 : Decoder (Array (Array (Array GoldilocksExt5))) :=
  vec (vec (vec ext5))

def preprocessedRound5 : Decoder (Array (Array (Array GoldilocksExt5))) := do
  let tag ← u8
  if tag == 0 then pure #[]
  else if tag == 1 then
    let r ← openedRound5
    ensure (!r.isEmpty)
    pure r
  else fail

def shardProof64With {P : Type} (proof : Decoder P) :
    Decoder (Stark.Proof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let active ← vec bool
  let stage1Commit ← cap1_64
  let stage2Commit ← cap1_64
  let quotientCommit ← cap1_64
  let intermediateAccumulators ← vec ext5
  let logDegrees ← vec u8
  let openingProof ← friProof64With proof
  let quotientOpened ← openedRound5
  let preprocessedOpened ← preprocessedRound5
  let stage1Opened ← openedRound5
  let stage2Opened ← openedRound5
  pure ⟨active, stage1Commit, stage2Commit, quotientCommit, intermediateAccumulators, logDegrees,
    quotientOpened, preprocessedOpened, stage1Opened, stage2Opened, openingProof⟩

def shardHeader64 : Decoder (ShardHeader Goldilocks Digest64) := do
  let active ← vec bool
  let stage1Commit ← cap1_64
  let logDegrees ← vec u8
  let claims ← vec (vec felt)
  pure { active, stage1Commit, logDegrees, claims }

def batchProof64With {P : Type} (proof : Decoder P) :
    Decoder (Stark.BatchProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let headers ← vec shardHeader64
  let messages ← vec batchMessage
  let proofs ← vec (shardProof64With proof)
  pure { preamble := { headers, messages }, proofs }

/-! ### Top-Level Framed Wire Encoders, Decoders & Byte-Level Verifiers -/

/-- Encode a transparent `v7` FRI proof with `[0xF9, 0x00, 0x00, 0x06]` framing. -/
def encodeFriProofV7 (f : V7FriProof) : ByteArray :=
  putFriProofWith putPrunedPaths64 v7TransparentHeader f

/-- Decode a transparent `v7` FRI proof (failing closed on wrong header or trailing bytes). -/
def decodeFriProofV7 (bytes : ByteArray) : Option V7FriProof :=
  Decoder.run (readHeader v7TransparentHeader *> friProof64With prunedPaths64) bytes

/-- Encode a hiding `v7-zk` FRI proof with `[0xF9, 0x02, 0x00, 0x06]` framing. -/
def encodeFriProofV7Zk (f : V7ZkFriProof) : ByteArray :=
  putFriProofWith putHidingPaths64 v7ZkHeader f

/-- Decode a hiding `v7-zk` FRI proof (failing closed on wrong header or trailing bytes). -/
def decodeFriProofV7Zk (bytes : ByteArray) : Option V7ZkFriProof :=
  Decoder.run (readHeader v7ZkHeader *> friProof64With hidingPaths64) bytes

/-- Encode a transparent `v7` single STARK proof with `[0xF9, 0x00, 0x00, 0x06]` framing. -/
def encodeStarkProofV7 (p : V7StarkProof) : ByteArray :=
  putShardProofWith putPrunedPaths64 v7TransparentHeader p

/-- Decode a transparent `v7` single STARK proof. -/
def decodeStarkProofV7 (bytes : ByteArray) : Option V7StarkProof :=
  Decoder.run (readHeader v7TransparentHeader *> shardProof64With prunedPaths64) bytes

/-- Encode a hiding `v7-zk` single STARK proof with `[0xF9, 0x02, 0x00, 0x06]` framing. -/
def encodeStarkProofV7Zk (p : V7ZkStarkProof) : ByteArray :=
  putShardProofWith putHidingPaths64 v7ZkHeader p

/-- Decode a hiding `v7-zk` single STARK proof. -/
def decodeStarkProofV7Zk (bytes : ByteArray) : Option V7ZkStarkProof :=
  Decoder.run (readHeader v7ZkHeader *> shardProof64With hidingPaths64) bytes

/-- Encode a transparent `v7` batch STARK proof with `[0xF9, 0x00, 0x00, 0x06]` framing. -/
def encodeBatchProofV7 (b : V7StarkBatch) : ByteArray :=
  putBatchWith putPrunedPaths64 v7TransparentHeader b

/-- Decode a transparent `v7` batch STARK proof. -/
def decodeBatchProofV7 (bytes : ByteArray) : Option V7StarkBatch :=
  Decoder.run (readHeader v7TransparentHeader *> batchProof64With prunedPaths64) bytes

/-- Encode a hiding `v7-zk` batch STARK proof with `[0xF9, 0x02, 0x00, 0x06]` framing. -/
def encodeBatchProofV7Zk (b : V7ZkStarkBatch) : ByteArray :=
  putBatchWith putHidingPaths64 v7ZkHeader b

/-- Decode a hiding `v7-zk` batch STARK proof. -/
def decodeBatchProofV7Zk (bytes : ByteArray) : Option V7ZkStarkBatch :=
  Decoder.run (readHeader v7ZkHeader *> batchProof64With hidingPaths64) bytes

/-- Byte-level verifier for framed transparent `v7` FRI proofs (delegating directly
to certified `Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity`). -/
def verifyFriProofBytesV7 (init : V7ProverTranscript) (params : FriParams)
    (claims : Array (CommitmentOpening GoldilocksExt5 Digest64)) (proofBytes : ByteArray) : Bool :=
  match decodeFriProofV7 proofBytes with
  | some proof => verifyFriTensorV7 init params claims proof
  | none => false

/-- Byte-level verifier for framed hiding `v7-zk` FRI proofs (delegating directly
to certified `Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity`). -/
def verifyFriProofBytesV7Zk (init : V7ProverTranscript) (params : FriParams)
    (claims : Array (CommitmentOpening GoldilocksExt5 Digest64)) (proofBytes : ByteArray) : Bool :=
  match decodeFriProofV7Zk proofBytes with
  | some proof => verifyFriTensorV7Zk init params claims proof
  | none => false

/-- Byte-level verifier for framed transparent `v7` STARK single proofs (delegating
directly to certified `Cryptix.CertiFRI.Stark.verifyTensorMultiArity`). -/
def verifyStarkProofBytesV7 (init : V7ProverTranscript) (sys : System Goldilocks Digest64)
    (claims : Array (Array Goldilocks)) (proofBytes : ByteArray) : Bool :=
  match decodeStarkProofV7 proofBytes with
  | some proof =>
    Stark.verifyTensorMultiArity v7InputMmcs v7FriMmcs v7Challenger init sys claims proof
  | none => false

/-- Byte-level verifier for framed hiding `v7-zk` STARK single proofs (delegating
directly to certified `Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk`). -/
def verifyStarkProofBytesV7Zk (hp : HidingParams) (init : V7ProverTranscript)
    (sys : System Goldilocks Digest64) (claims : Array (Array Goldilocks))
    (proofBytes : ByteArray) : Bool :=
  match decodeStarkProofV7Zk proofBytes with
  | some proof =>
    Stark.verifyTensorMultiArityZk hp v7ZkInputMmcs v7ZkFriMmcs v7Challenger init sys claims proof
  | none => false

end WireV7

end Cryptix.CertiFRI.Prover
