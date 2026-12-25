import Cryptix.CertiFRI.Stark.Verifier

/-!
# The batch verifier with stage-1 pinning

A variant of the tensor-batched batch verifiers (`verifyBatchTensor`,
`verifyBatchTensorMultiArity`) that pins the stage-1 columns before the
lookup challenges. Port of multi-stark's batch verifier under
`ProofConfig::stage_1_pinning` (`src/batch.rs`, "Stage-1 pinning";
`src/pinning.rs`). The verifiers of `Cryptix/CertiFRI/Stark/Verifier.lean` are not
changed; this file only adds functions.

## Why

Beyond the unique-decoding radius a committed stage-1 matrix can be close to
several codewords, and the transcripts of the shards fork after the lookup
challenges `β`, `γ`. Without more, a prover may pick after `β`, `γ` which
codeword each shard follows. One out-of-domain point `z₀`, drawn after every
stage-1 commitment and before `β`, with the values of every stage-1 column at
`z₀` absorbed before `β` and checked by the opening proofs, fixes one codeword
per pair (shard, active circuit) except with small probability
(`Proofs/CryptixProofs/CertiFRI/Exec/Stark/JohnsonPinning.lean`, `PinnedDoomed`).

## The transcript

1. As in `verifyBatchTensor`: the seed, then `batchFirstMessage` (the shape of
   the system, the fixed commitment, every shard's header, the messages).
2. `z₀`: one extension element is squeezed (`sampleExt`); nothing is absorbed
   back.
3. `pinnedMessage`: every claimed value at `z₀`, as an extension element, for
   every shard in order, for every active circuit of the shard in active
   order, the values of its fixed columns (if it has a fixed trace) and then
   of its main columns, in column order. No lengths: the layout is checked
   against the headers (`pinsOk`).
4. `β`, `γ` (`lookupChallenges`) and everything after them as in
   `verifyBatchTensor`, each shard from the shared state after absorbing its
   position.

## The opening proof of a shard

The opening claims (`openingClaimsPinned`) are those of `openingClaims` with
one more point on the matrices of the stage-1 columns: the main matrix of
every active circuit and the fixed matrix of every active circuit that has
one are opened at `ζ`, at `ζ * g` and then at `z₀`, with the claimed values of
step 3 at `z₀`. The order of the commitments and of the matrices is that of
`openingClaims`. The proof does not repeat the values at `z₀`: its rows of
opened values are those of a proof without pinning. `z₀` must not be zero and
must lie outside the trace domain and the committed coset of every active
circuit of the shard (`pinningPointOk`).

## The proof layout

`PinnedBatchProof`: the batch proof (preamble, shard proofs) and the claimed
values `pinned`, indexed by shard, active position and column. On the wire
(`Cryptix/CertiFRI/P3/Wire.lean`, `decodeBatchPinned`) the claimed values follow the
shard proofs.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.Fri

/-- A batch proof under stage-1 pinning: a batch proof and, for every shard,
for every active circuit in active order, the claimed values at `z₀` of its
fixed columns (none if it has no fixed trace) followed by its main columns. -/
structure PinnedBatchProof (F EF D InputProof CommitProof : Type) where
  /-- The preamble and the shard proofs. -/
  batch : BatchProof F EF D InputProof CommitProof
  /-- The claimed values at `z₀`, by shard, active position and column. -/
  pinned : Array (Array (Array EF))

section Layout

variable {F EF D : Type}

/-- The number of fixed columns of circuit `ci` that are pinned: its fixed
width if it has a fixed trace, zero otherwise. -/
def pinnedFixedWidth (sys : System F D) (ci : Nat) : Nat :=
  if (sys.preprocessedIndices.getD ci none).isSome then
    (sys.circuits.getD ci default).preprocessedWidth
  else 0

/-- The number of values claimed at `z₀` for circuit `ci`: its pinned fixed
columns and its main columns. -/
def pinnedWidth (sys : System F D) (ci : Nat) : Nat :=
  pinnedFixedWidth sys ci + (sys.circuits.getD ci default).mainWidth

/-- The claimed values of one shard have the layout fixed by its activation
bitmap: one row per active circuit, of `pinnedWidth` values. -/
def shardPinsOk (sys : System F D) (active : Array Bool) (pins : Array (Array EF)) : Bool :=
  pins.size == (activeIndices active).length
    && (activeIndices active).zipIdx.all fun (ci, pos) =>
      (pins.getD pos #[]).size == pinnedWidth sys ci

/-- The claimed values of a batch have one entry per header, each with the
layout of `shardPinsOk`. -/
def pinsOk (sys : System F D) (preamble : BatchPreamble F D)
    (pinned : Array (Array (Array EF))) : Bool :=
  pinned.size == preamble.headers.size
    && (preamble.headers.toList.zip pinned.toList).all fun (h, pins) =>
      shardPinsOk sys h.active pins

/-- What the verifier absorbs after `z₀`: every claimed value, as an extension
element, in the order shard, active circuit, column. -/
def pinnedMessage (pinned : Array (Array (Array EF))) : List (Observation F EF D) :=
  pinned.toList.flatMap fun shard => shard.toList.flatMap fun row => row.toList.map .ext

end Layout

section Openings

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- **The opening claims under pinning**: those of `openingClaims`, with the
main matrix of every active circuit and the fixed matrix of every active
circuit that has one opened at `ζ`, `ζ * g` and then `z0`. The values at `z0`
are the circuit's row of `pins`: its first `pinnedFixedWidth` values for the
fixed matrix, the rest for the main matrix. -/
def openingClaimsPinned (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (zeta z0 : EF) (pins : Array (Array EF)) : Array (CommitmentOpening EF D) :=
  let act := activeIndices proof.active
  let twoPoints (k : Nat) : List EF := [zeta, nextPoint (F := F) k zeta]
  let threePoints (k : Nat) : List EF := [zeta, nextPoint (F := F) k zeta, z0]
  let fixedPins (ci pos : Nat) : Array EF := (pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci)
  let mainPins (ci pos : Nat) : Array EF :=
    (pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size
  let traces (opened : Array (Array (Array EF))) (points : Nat → List EF) :
      Array (MatrixOpening EF) :=
    (act.zipIdx.map fun (_, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening k (points k) (opened.getD pos #[])).toArray
  let stage1 : Array (MatrixOpening EF) :=
    (act.zipIdx.map fun (ci, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening k (threePoints k) ((proof.stage1Opened.getD pos #[]).push (mainPins ci pos))).toArray
  let fixed : Array (MatrixOpening EF) :=
    ((List.range sys.circuits.size).filterMap fun ci =>
      if (sys.preprocessedIndices.getD ci none).isNone then none
      else
        let rows := preprocessedRows sys proof ci
        match act.idxOf? ci with
        | some pos =>
          let k := proof.logDegrees.getD pos 0
          some (matrixOpening k (threePoints k) (rows.push (fixedPins ci pos)))
        | none =>
          some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
            [zeta] rows)).toArray
  #[{ commitment := proof.stage1Commit, matrices := stage1 },
    { commitment := proof.stage2Commit, matrices := traces proof.stage2Opened twoPoints },
    { commitment := proof.quotientCommit, matrices := traces proof.quotientOpened fun _ => [zeta] }]
    ++ match sys.preprocessedCommit with
      | some c => #[{ commitment := c, matrices := fixed }]
      | none => #[]

/-- **`z0` is usable for a shard**: it is not zero, and for every active circuit,
with a trace of `2 ^ k` rows, it is outside the trace domain (`z0 ^ (2 ^ k) ≠ 1`)
and outside the coset of `2 ^ (k + logBlowup)` points the columns are committed
on (`(z0 / shift) ^ (2 ^ (k + logBlowup)) ≠ 1`, `shift` the coset shift). -/
def pinningPointOk (logBlowup : Nat) (proof : Proof F EF D InputProof CommitProof) (z0 : EF) :
    Bool :=
  let unshifted := z0 * ExtensionOps.embed (TwoAdicOps.cosetShift (F := F))⁻¹
  !(z0 == 0)
    && (List.range (activeIndices proof.active).length).all fun pos =>
      let k := proof.logDegrees.getD pos 0
      !(fieldPowTwo z0 k == 1) && !(fieldPowTwo unshifted (k + logBlowup) == 1)

end Openings

section Verify

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- **The checks of one shard after the lookup challenges, under pinning**, from
the challenger in state `s`: as `checkAfterChallengesTensor` (or
`checkAfterChallengesTensorMultiArity` if `multiArity`), with the opening claims
of `openingClaimsPinned` for the point `z0` and the shard's claimed values
`pins`, and `z0` usable for the shard (`pinningPointOk`). -/
def checkAfterChallengesPinned (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) (s : σ)
    (beta gamma acc z0 : EF) (pins : Array (Array EF)) : Bool :=
  let ch := mainChallenges chal s proof
  let claims := openingClaimsPinned sys proof ch.zeta z0 pins
  zetaOk proof ch.zeta
    && pinningPointOk sys.fri.logBlowup proof z0
    && tensorCapOk sys.fri (claimShape claims)
    && (if multiArity then
          verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal ch.state sys.fri claims
            proof.openingProof
        else
          verifyClaimsFromTensor inputMmcs friMmcs chal ch.state sys.fri claims proof.openingProof)
    && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta

/-- The check of shard `shard` of a batch under pinning: as `shardOkTensor`,
with `checkAfterChallengesPinned` for the point `z0` and the shard's claimed
values `pins`. -/
def shardOkPinned [BEq D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : System F D) (s : σ) (beta gamma z0 : EF) (shard : Nat)
    (header : ShardHeader F D) (pins : Array (Array EF))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  shapeOk sys proof
    && header.active == proof.active
    && header.stage1Commit == proof.stage1Commit
    && header.logDegrees == proof.logDegrees
    &&
      let acc := claimsAccumulator beta gamma header.claims
      acc.1 && checkAfterChallengesPinned multiArity inputMmcs friMmcs chal sys proof
        (chal.observe s (observeNat shard)) beta gamma acc.2 z0 pins

/-- **The batch verifier under stage-1 pinning.** Accept `pb` as a batch proof
for the system `sys`: there is a shard, one proof per header, the claimed values
at `z₀` have the layout the headers fix (`pinsOk`), no message of the batch is
zero, every shard passes its check (`shardOkPinned`) under the shared challenges,
and the residuals and the lookup sum of the batch's messages add up to zero.
The transcript is: `batchFirstMessage`, squeeze `z₀`, `pinnedMessage`, then
`lookupChallenges`. With `multiArity` the opening proofs fold with variable
arity (`verifyClaimsFromTensorMultiArity`). -/
def verifyBatchPinned [BEq D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  let batch := pb.batch
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    && pinsOk sys batch.preamble pb.pinned
    &&
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (hp, shard) =>
          shardOkPinned multiArity inputMmcs friMmcs chal sys lc.2.2 lc.1 lc.2.1 z0.1 shard hp.1
            (pb.pinned.getD shard #[]) hp.2)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

/-- `verifyBatchPinned` with binary folding: the pinned counterpart of
`verifyBatchTensor`. -/
def verifyBatchTensorPinned [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchPinned false inputMmcs friMmcs chal init sys pb

/-- `verifyBatchPinned` with variable-arity folding: the pinned counterpart of
`verifyBatchTensorMultiArity`. -/
def verifyBatchTensorMultiArityPinned [BEq D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) : Bool :=
  verifyBatchPinned true inputMmcs friMmcs chal init sys pb

end Verify

end Cryptix.CertiFRI.Stark
