import CertiFriP3.VerifyBytes

/-!
# The compact proof format of Ix's outer proofs, and its two byte-level verifiers

Ix ships the outer proof of its Endpoint 1 (`IXSTARK6`) in a fixed-shape *compact* encoding of a
single multi-stark `Proof` (`crates/stark-shrinker/src/compact_codec.rs`, `encode_v6` /
`decode_v6`): bincode without any length the verifier already knows. This file decodes and
encodes it (`compactProof`, `encCompactProof`) and gives two verifiers of the bytes:

* `Profile.verifyCompactSingleBytes`: the proof under multi-stark's **single-proof** transcript
  (`System::verify_multiple_claims`, domain `multi-stark/v6/transcript/single`), the protocol of
  the proofs Ix ships: the single-proof verifier `Stark.verifyTensorMultiArity` (or
  `Stark.verifyTensor` for binary folding) with the `v6` single-proof challenger.
* `Profile.verifyCompactBytes`: the same bytes read as the proof of a **batch of one shard**
  (multi-stark's `prove_one_shard` / `verify_one_shard`, domain
  `multi-stark/v6/transcript/batch`): the header of the shard is the proof's bitmap, stage-1
  commitment and heights with the expected claims, and the batch has no messages. The batch is
  re-encoded in the bincode format and checked by `Profile.verifyBytes`.

The two transcripts give different challenges: a proof accepted by one is, in general, rejected
by the other. Both read the same bytes with the same decoder.

## The format

All integers are little-endian; a field element is its canonical `u64` (a value of `p` or more is
rejected); an extension element is its three coordinates; a digest is its 32 bytes. With `n` the
number of circuits of the key and `m` the number of active circuits:

```text
u8 version = 1
ceil(n / 8) bytes  activation bitmap, bit i of byte j for circuit 8 j + i; unused bits zero
m bytes            log trace height of each active circuit
m ext              lookup sum leaving each active circuit
3 caps             stage-1, stage-2, quotient commitments
OOD rounds         stage 1, stage 2, quotient, then the fixed traces if the key has a
                   commitment to them: per matrix, per point, `width` ext values
u8 R, R bytes      number of folding rounds and the log-arity of each
R caps             commit-phase commitments
R + 1 felt         commit grinding witnesses, query grinding witness
2 ^ lfp ext        final polynomial
per input batch    numQueries x per matrix `width` felt, then the Merkle multi-proof
per round          numQueries x (2 ^ arity - 1) ext, then the Merkle multi-proof
```

A cap of height `h` has `2 ^ min(capHeight, h)` roots; the verifiers here require `capHeight = 0`
(one root), as the keys they accept do (`Key.buildSystem`). The transparent Merkle multi-proof is
a `u32` count and that many digests (`prunedHashes`).

Every width, point count and count of the layout comes from the key and from the bitmap and
heights already read (`CompactShape`), as in Rust's `compute_layout`. The log-arities are checked
as Rust checks them (`aritiesOk`): each is between `1` and `maxLogArity` and at most the remaining
log height, which must end at `logBlowup + logFinalPolyLen`.

## Canonicity

`decodeCompactWith` accepts bytes only if re-encoding the decoded proof gives them back, as Ix's
`decode_outer_proof` does; so every proof has at most one accepted encoding
(`decodeCompactWith_canonical`, proved in the proofs package).

## Hiding proofs

The layout is generic over what the hiding (`v6-zk`) format adds (`CompactShape`): the LDE height
shift `ldeShift` (`1`), the mask matrix of stage 2 when more than one circuit is active
(`stage2Mask`), the randomizer matrix of the quotient round (`quotientRandomizer`), the point
counts, and the Merkle multi-proof codec (`compactProof` takes it as an argument; the hiding one is
a `u16` group count, each group a `u32` count of 16-byte salts, then the transparent
multi-proof).
-/

namespace CertiFri.P3.Wire

open CertiFri CertiFri.Stark Decoder

/-! ## The layout -/

/-- What the compact layout reads of one circuit of a key. -/
structure CompactCircuit where
  /-- Width of the main trace. -/
  mainWidth : Nat
  /-- Width of the lookup trace. -/
  stage2Width : Nat
  /-- Width of the opened quotient row, in base-field columns. -/
  quotientWidth : Nat
  /-- Width of the fixed trace. -/
  preprocessedWidth : Nat
  /-- Whether the circuit has a fixed trace under the commitment. -/
  hasPreprocessed : Bool
  /-- Points at which an active main trace is opened. -/
  mainPoints : Nat := 2
  /-- Points at which an active fixed trace is opened. -/
  preprocessedPoints : Nat := 2
  deriving Repr, DecidableEq, Inhabited

/-- Everything the compact layout reads of a key and its parameters. -/
structure CompactShape where
  /-- The circuits, in order. -/
  circuits : Array CompactCircuit
  /-- Whether the key commits to fixed traces; then their round is present. -/
  hasPreprocessedCommit : Bool
  /-- Log of the blowup. -/
  logBlowup : Nat
  /-- Log of the number of roots of a cap. -/
  capHeight : Nat
  /-- Log of the coefficient count of the final polynomial. -/
  logFinalPolyLen : Nat
  /-- Largest log-arity of a folding round. -/
  maxLogArity : Nat
  /-- Number of query indices. -/
  numQueries : Nat
  /-- Added to the log height of the largest trace to get that of its LDE beyond the blowup:
  `0` transparent, `1` hiding. -/
  ldeShift : Nat := 0
  /-- Whether stage 2 carries a mask matrix of width `3 (m - 1)` when `m > 1` circuits are
  active (hiding). -/
  stage2Mask : Bool := false
  /-- The width of the randomizer matrix of the quotient round, if any (hiding). -/
  quotientRandomizer : Option Nat := none
  /-- Points at which the fixed trace of an inactive circuit is opened. -/
  inactivePreprocessedPoints : Nat := 1
  deriving Repr, DecidableEq, Inhabited

/-- The compact layout of a transparent `v6` key: main and fixed traces of active circuits opened
at two points, the quotient of `quotientDegree` chunks of three coordinates. -/
def Key.compactShape (k : Key) : CompactShape where
  circuits := (k.circuits.zipIdx).map fun (c, ci) =>
    { mainWidth := c.mainWidth
      stage2Width := c.stage2Width
      quotientWidth := c.quotientDegree * 3
      preprocessedWidth := c.preprocessedWidth
      hasPreprocessed := (k.preprocessedIndices.getD ci none).isSome }
  hasPreprocessedCommit := k.preprocessedCommit.isSome
  logBlowup := k.params.logBlowup
  capHeight := k.params.capHeight
  logFinalPolyLen := k.params.logFinalPolyLen
  maxLogArity := k.params.maxLogArity
  numQueries := k.params.numQueries

namespace CompactShape

variable (sh : CompactShape)

/-- The circuit at position `ci`. -/
def circuit (ci : Nat) : CompactCircuit := sh.circuits.getD ci default

/-- `(points, width)` of the stage-1 matrices of the active circuits `act`. -/
def stage1Shapes (act : List Nat) : List (Nat × Nat) :=
  act.map fun ci => ((sh.circuit ci).mainPoints, (sh.circuit ci).mainWidth)

/-- `(points, width)` of the stage-2 matrices. -/
def stage2Shapes (act : List Nat) : List (Nat × Nat) :=
  act.map (fun ci => (2, (sh.circuit ci).stage2Width)) ++
    (if sh.stage2Mask && decide (1 < act.length) then [(1, (act.length - 1) * 3)] else [])

/-- `(points, width)` of the quotient matrices. -/
def quotientShapes (act : List Nat) : List (Nat × Nat) :=
  act.map (fun ci => (1, (sh.circuit ci).quotientWidth)) ++
    (match sh.quotientRandomizer with
      | some w => [(1, w)]
      | none => [])

/-- `(points, width)` of the fixed-trace matrices, one per circuit with a fixed trace. -/
def preprocessedShapes (active : Array Bool) : List (Nat × Nat) :=
  (List.range sh.circuits.size).filterMap fun ci =>
    let c := sh.circuit ci
    if c.hasPreprocessed then
      some (if active.getD ci false then c.preprocessedPoints else sh.inactivePreprocessedPoints,
        c.preprocessedWidth)
    else none

/-- The widths of the matrices under each input commitment of the opening proof: stage 1,
stage 2, quotient, then the fixed traces if the key commits to them. -/
def batchWidths (active : Array Bool) : List (List Nat) :=
  let act := activeIndices active
  [(sh.stage1Shapes act).map (·.2), (sh.stage2Shapes act).map (·.2),
      (sh.quotientShapes act).map (·.2)] ++
    (if sh.hasPreprocessedCommit then [(sh.preprocessedShapes active).map (·.2)] else [])

/-- The folding schedule is that of Rust's codec: every log-arity is at least `1`, at most
`maxLogArity` and at most the log height left, starting from `maxLogLde`, and the log height left
at the end is `logBlowup + logFinalPolyLen`. -/
def aritiesOk (maxLogLde : Nat) : List Nat → Bool
  | [] => maxLogLde == sh.logBlowup + sh.logFinalPolyLen
  | la :: rest =>
    decide (1 ≤ la) && decide (la ≤ sh.maxLogArity) && decide (la ≤ maxLogLde) &&
      aritiesOk (maxLogLde - la) rest

end CompactShape

/-! ## Decoding -/

/-- The version byte of the compact format. -/
def compactVersion : Nat := 1

/-- The bits of one byte of the activation bitmap of which the first `used` are bits of the
bitmap: the byte must have no bit set at or above `used`. -/
def activeByte (used : Nat) : Decoder (Array Bool) := do
  let b ← u8
  ensure (decide (b < 2 ^ used))
  pure ((Array.range used).map fun i => b.testBit i)

/-- The activation bitmap of `n` circuits: `ceil(n / 8)` bytes, least significant bit first. -/
def activeBits (n : Nat) : Decoder (Array Bool) := do
  let groups ← (Array.range ((n + 7) / 8)).mapM fun j => activeByte (min 8 (n - 8 * j))
  pure (groups.foldl (· ++ ·) #[])

/-- One round of opened values: for each `(points, width)`, `points` rows of `width` extension
values. -/
def oodRound (shapes : List (Nat × Nat)) : Decoder (Array (Array (Array GoldilocksExt3))) :=
  shapes.toArray.mapM fun s => many (many ext3 s.2) s.1

/-- The transparent Merkle multi-proof: a `u32` count, then that many digests. -/
def prunedHashes : Decoder (PrunedPaths Digest) := do
  let n ← u32
  let hs ← many digest n
  pure { siblingHashes := hs }

/-- **The compact proof decoder**, given the layout `sh` and the decoders of the multi-proofs of
the input commitments (`ip`) and of the folding rounds (`cp`). Requires `capHeight = 0`. -/
def compactProof {IP CP : Type} (sh : CompactShape) (ip : Decoder IP) (cp : Decoder CP) :
    Decoder (Proof Goldilocks GoldilocksExt3 Digest IP CP) := do
  let version ← u8
  ensure (version == compactVersion)
  ensure (sh.capHeight == 0)
  let active ← activeBits sh.circuits.size
  let act := activeIndices active
  ensure (!act.isEmpty)
  let logDegrees ← many u8 act.length
  let accs ← many ext3 act.length
  let stage1Commit ← digest
  let stage2Commit ← digest
  let quotientCommit ← digest
  let stage1Opened ← oodRound (sh.stage1Shapes act)
  let stage2Opened ← oodRound (sh.stage2Shapes act)
  let quotientOpened ← oodRound (sh.quotientShapes act)
  let preprocessedOpened ←
    if sh.hasPreprocessedCommit then oodRound (sh.preprocessedShapes active) else pure #[]
  let rounds ← u8
  let arities ← many u8 rounds
  ensure (sh.aritiesOk (logDegrees.foldl max 0 + sh.ldeShift + sh.logBlowup) arities.toList)
  let commits ← many digest rounds
  let pows ← many felt rounds
  let queryPow ← felt
  let finalPoly ← many ext3 (2 ^ sh.logFinalPolyLen)
  let inputs ← (sh.batchWidths active).toArray.mapM fun ws => do
    let openedValues ← many (ws.toArray.mapM fun w => many felt w) sh.numQueries
    let openingProof ← ip
    pure ({ openedValues, openingProof } : BatchOpening Goldilocks IP)
  let steps ← arities.mapM fun la => do
    let siblingValues ← many (many ext3 (2 ^ la - 1)) sh.numQueries
    let openingProof ← cp
    pure ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 CP)
  pure
    { active, stage1Commit, stage2Commit, quotientCommit, intermediateAccumulators := accs,
      logDegrees, quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
      openingProof :=
        { commitPhaseCommits := commits, commitPowWitnesses := pows, inputOpenings := inputs,
          commitPhaseOpenings := steps, finalPoly, queryPowWitness := queryPow } }

/-! ## Encoding -/

/-- One byte of the activation bitmap from up to eight bits, the first the least significant. -/
def encActiveByte (bits : List Bool) : UInt8 :=
  UInt8.ofNat ((bits.zipIdx.map fun (b, i) => if b then 2 ^ i else 0).sum)

/-- The activation bitmap: `ceil(n / 8)` bytes. -/
def encActive (active : Array Bool) : List UInt8 :=
  (List.range ((active.size + 7) / 8)).map fun j =>
    encActiveByte ((active.toList.drop (8 * j)).take 8)

/-- One round of opened values, with no length. -/
def encRound (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  encMany (encMany (encMany encExt3)) r

/-- The transparent Merkle multi-proof. -/
def encPrunedHashes (p : PrunedPaths Digest) : List UInt8 :=
  encU32 p.siblingHashes.size ++ encMany encDigest p.siblingHashes

/-- **The compact proof encoder** (`encode_v6`), given the encoders of the multi-proofs. The
fixed-trace round is written only when it has matrices. -/
def encCompactProof {IP CP : Type} (encIP : IP → List UInt8) (encCP : CP → List UInt8)
    (p : Proof Goldilocks GoldilocksExt3 Digest IP CP) : List UInt8 :=
  let f := p.openingProof
  encU8 compactVersion ++ encActive p.active ++ encMany encU8 p.logDegrees
    ++ encMany encExt3 p.intermediateAccumulators
    ++ encDigest p.stage1Commit ++ encDigest p.stage2Commit ++ encDigest p.quotientCommit
    ++ encRound p.stage1Opened ++ encRound p.stage2Opened ++ encRound p.quotientOpened
    ++ encRound p.preprocessedOpened
    ++ encU8 f.commitPhaseOpenings.size ++ encMany (fun s => encU8 s.logArity) f.commitPhaseOpenings
    ++ encMany encDigest f.commitPhaseCommits ++ encMany encFelt f.commitPowWitnesses
    ++ encFelt f.queryPowWitness ++ encMany encExt3 f.finalPoly
    ++ encMany (fun o => encMany (encMany (encMany encFelt)) o.openedValues ++ encIP o.openingProof)
      f.inputOpenings
    ++ encMany (fun s => encMany (encMany encExt3) s.siblingValues ++ encCP s.openingProof)
      f.commitPhaseOpenings

/-- **Decode a compact proof**, failing on trailing bytes and on any encoding other than the one
`encCompactProof` writes for the decoded proof. -/
def decodeCompactWith {IP CP : Type} (sh : CompactShape) (ip : Decoder IP) (cp : Decoder CP)
    (encIP : IP → List UInt8) (encCP : CP → List UInt8) (bytes : ByteArray) :
    Option (Proof Goldilocks GoldilocksExt3 Digest IP CP) :=
  match run (compactProof sh ip cp) bytes with
  | some p => if encCompactProof encIP encCP p == bytes.data.toList then some p else none
  | none => none

/-- **Decode a transparent compact proof** (`decode_v6`, with the re-encoding check of Ix's
`decode_outer_proof`). -/
def decodeCompactV6 (sh : CompactShape) (bytes : ByteArray) : Option ShardProof :=
  decodeCompactWith sh prunedHashes prunedHashes encPrunedHashes encPrunedHashes bytes

/-- **Encode a transparent compact proof** (`encode_v6`). -/
def encodeCompactV6 (p : ShardProof) : ByteArray :=
  ⟨(encCompactProof encPrunedHashes encPrunedHashes p).toArray⟩

/-! ## The bincode encoding of a batch

The encoder of the batch format `decodeBatch` reads (`CertiFriP3/Wire.lean`), so that a decoded
compact proof can be checked by the byte-level batch verifier. -/

/-- A `bool`. -/
def encBool (b : Bool) : List UInt8 := encU8 (if b then 1 else 0)

/-- A cap of one root. -/
def encCap1 (d : Digest) : List UInt8 := encU64 1 ++ encDigest d

/-- A pruned Merkle multi-proof. -/
def encPrunedPaths (p : PrunedPaths Digest) : List UInt8 := encVec encDigest p.siblingHashes

/-- The openings of one input commitment. -/
def encBatchOpening (o : BatchOpening Goldilocks (PrunedPaths Digest)) : List UInt8 :=
  encVec (encVec (encVec encFelt)) o.openedValues ++ encPrunedPaths o.openingProof

/-- The openings of one folding round. -/
def encCommitPhaseStep (s : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) : List UInt8 :=
  encU8 s.logArity ++ encVec (encVec encExt3) s.siblingValues ++ encPrunedPaths s.openingProof

/-- An opening proof. -/
def encFriProof
    (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    List UInt8 :=
  encVec encCap1 f.commitPhaseCommits ++ encVec encFelt f.commitPowWitnesses
    ++ encVec encBatchOpening f.inputOpenings ++ encVec encCommitPhaseStep f.commitPhaseOpenings
    ++ encVec encExt3 f.finalPoly ++ encFelt f.queryPowWitness

/-- One round of opened values. -/
def encOpenedRound (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  encVec (encVec (encVec encExt3)) r

/-- The fixed-trace round: absent (`None`) when it has no matrices. -/
def encPreprocessedRound (r : Array (Array (Array GoldilocksExt3))) : List UInt8 :=
  if r.size = 0 then encU8 0 else encU8 1 ++ encOpenedRound r

/-- One shard proof. -/
def encShardProof (p : ShardProof) : List UInt8 :=
  encVec encBool p.active ++ encCap1 p.stage1Commit ++ encCap1 p.stage2Commit
    ++ encCap1 p.quotientCommit ++ encVec encExt3 p.intermediateAccumulators
    ++ encVec encU8 p.logDegrees ++ encFriProof p.openingProof ++ encOpenedRound p.quotientOpened
    ++ encPreprocessedRound p.preprocessedOpened ++ encOpenedRound p.stage1Opened
    ++ encOpenedRound p.stage2Opened

/-- One shard header. -/
def encShardHeader (h : ShardHeader Goldilocks Digest) : List UInt8 :=
  encVec encBool h.active ++ encCap1 h.stage1Commit ++ encVec encU8 h.logDegrees
    ++ encVec (encVec encFelt) h.claims

/-- A batch proof. -/
def encBatch (b : Batch) : List UInt8 :=
  encVec encShardHeader b.preamble.headers ++ encMessages b.preamble.messages
    ++ encVec encShardProof b.proofs

/-- Encode a batch proof. -/
def encodeBatch (b : Batch) : ByteArray := ⟨(encBatch b).toArray⟩

/-- Below `2 ^ 64`, the bound of a bincode length. -/
def lenOk (n : Nat) : Bool := decide (n < 18446744073709551616)

/-- Every length of a round of opened values fits a `u64`. -/
def roundWireOk (r : Array (Array (Array GoldilocksExt3))) : Bool :=
  lenOk r.size && r.all fun m => lenOk m.size && m.all fun row => lenOk row.size

/-- A shard proof fits the batch format: every length fits a `u64`, every height and log-arity a
byte. -/
def shardProofWireOk (p : ShardProof) : Bool :=
  let f := p.openingProof
  lenOk p.active.size && lenOk p.intermediateAccumulators.size && lenOk p.logDegrees.size
    && p.logDegrees.all (· < 256)
    && lenOk f.commitPhaseCommits.size && lenOk f.commitPowWitnesses.size
    && lenOk f.inputOpenings.size
    && f.inputOpenings.all (fun o => lenOk o.openedValues.size
      && o.openedValues.all (fun q => lenOk q.size && q.all fun row => lenOk row.size)
      && lenOk o.openingProof.siblingHashes.size)
    && lenOk f.commitPhaseOpenings.size
    && f.commitPhaseOpenings.all (fun s => decide (s.logArity < 256)
      && lenOk s.siblingValues.size && s.siblingValues.all (fun v => lenOk v.size)
      && lenOk s.openingProof.siblingHashes.size)
    && lenOk f.finalPoly.size
    && roundWireOk p.quotientOpened && roundWireOk p.preprocessedOpened
    && roundWireOk p.stage1Opened && roundWireOk p.stage2Opened

/-- A batch fits the batch format. -/
def batchWireOk (b : Batch) : Bool :=
  lenOk b.preamble.headers.size
    && b.preamble.headers.all (fun h => lenOk h.active.size && lenOk h.logDegrees.size
      && h.logDegrees.all (· < 256) && lenOk h.claims.size && h.claims.all fun c => lenOk c.size)
    && lenOk b.preamble.messages.size && b.preamble.messages.all (fun m => lenOk m.args.size)
    && lenOk b.proofs.size && b.proofs.all shardProofWireOk

/-! ## A single proof as a batch of one shard -/

/-- The batch of one shard that a single proof and its claims describe: one header (the proof's
bitmap, stage-1 commitment and heights, and the claims), no messages, the proof. -/
def oneShardBatch (claims : Array (Array Goldilocks)) (p : ShardProof) : Batch :=
  ⟨⟨#[⟨p.active, p.stage1Commit, p.logDegrees, claims⟩], #[]⟩, #[p]⟩

/-- The bincode bytes of the batch of one shard that compact bytes describe with the claims
`claimsBytes`, for the key `key`, if both decode and the batch fits the batch format. -/
def compactToBatchBytes (key : Key) (claimsBytes compactBytes : ByteArray) : Option ByteArray :=
  match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
  | some claims, some p =>
    let b := oneShardBatch claims p
    if batchWireOk b then some (encodeBatch b) else none
  | _, _ => none

/-- The batch of one shard that compact bytes and claims describe for the key `key`, or the
empty batch. -/
def compactBatchOf (key : Key) (claimsBytes compactBytes : ByteArray) : Batch :=
  match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
  | some claims, some p =>
    let b := oneShardBatch claims p
    if batchWireOk b then b else ⟨⟨#[], #[]⟩, #[]⟩
  | _, _ => ⟨⟨#[], #[]⟩, #[]⟩

end CertiFri.P3.Wire

namespace CertiFri.P3

open CertiFri CertiFri.Stark CertiFri.P3.Wire

/-- The state of the `v6` single-proof challenger when the verifier starts: the seed, then the
extension degree, the modulus tag and the digest of the circuits (`System::observe_shape`, the
part before the circuit count). Observing does not hash, so it is the batch challenger's initial
state `v6BatchInit`; the two differ in the key of every hash. -/
def v6SingleInit (k : Key) : ChallengerState :=
  challenger3V6Single.observeAll (ChallengerState.new (v6Seed k.params))
    [observeNat 3, observeNat 2, .digest k.vkDigest]

end CertiFri.P3

namespace CertiFri.Stark

open CertiFri.P3 CertiFri.P3.Wire

/-! ## The verifier of one shard -/

/-- **The byte-level verifier of compact bytes as a batch of one shard.** The key and the claims
decode, the compact bytes decode for the key's layout (`decodeCompactV6` of `Key.compactShape`),
the batch of one shard they describe with no messages (`oneShardBatch`) fits the batch format, and
`Profile.verifyBytes` accepts its bincode encoding for the key, the claims and no messages. -/
def Profile.verifyCompactBytes (P : Profile) (vkBytes claimsBytes compactBytes : ByteArray) :
    Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    match compactToBatchBytes key claimsBytes compactBytes with
    | some batchBytes => P.verifyBytes vkBytes claimsBytes (encodeMessages #[]) batchBytes
    | none => false

/-! ## The single-proof verifier -/

/-- The single-proof verifier of the profile on a decoded proof, from the challenger state
`init`: `Stark.verifyTensorMultiArity` if the profile folds by more than two,
`Stark.verifyTensor` otherwise, with the `v6` Merkle trees (whose leaf and node keys the
single-proof and batch domains share) and the `v6` single-proof challenger. -/
def Profile.verifySingle (P : Profile) (init : ChallengerState) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (p : ShardProof) : Bool :=
  if P.multiArity then
    verifyTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single init sys claims p
  else
    verifyTensor v6InputMmcs v6FriMmcs challenger3V6Single init sys claims p

/-- **The check a profile makes on a decoded single proof** for the key `key` with system `sys`
and the claims `claims`: the profile's checks on the batch of one shard the proof and the claims
describe (`Profile.preambleChecks`: size bounds, fixed traces active if asked, canonical grinding
witnesses), then the single-proof verifier from the key's initial single-proof state. -/
def Profile.singleCheck (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (p : ShardProof) : Bool :=
  P.preambleChecks sys (oneShardBatch claims p) && P.verifySingle (v6SingleInit key) sys claims p

/-- **The byte-level verifier of compact single proofs**, the protocol of the proofs Ix ships
(`System::verify_multiple_claims`). In order:

1. the profile is neither hiding nor pinned;
2. the key decodes and passes its checks, describes a system without stage-1 pinning
   (`Key.toSystem`), and has the profile's FRI parameters;
3. the claims and the compact proof decode (`decodeClaims`, `decodeCompactV6`);
4. the single check accepts (`Profile.singleCheck`);
5. the claims pass the profile's statement checks, with no messages. -/
def Profile.verifyCompactSingleBytes (P : Profile) (vkBytes claimsBytes compactBytes : ByteArray) :
    Bool :=
  if P.zk || P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
          | some claims, some p =>
            P.singleCheck key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false

end CertiFri.Stark
