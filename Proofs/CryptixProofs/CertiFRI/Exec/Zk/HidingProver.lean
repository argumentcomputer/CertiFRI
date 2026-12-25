import CryptixProofs.CertiFRI.Exec.Zk.HidingProverMmcs
import CryptixProofs.CertiFRI.Exec.Zk.HidingProverChallenger
import CryptixProofs.CertiFRI.Exec.HonestProver.Prover

/-!
# The honest prover of hiding single proofs, against the byte oracle

`hidingSingleProve` is the oracle-level honest prover of a hiding (`v6-zk`) single proof: the
proof `Proof::to_bytes` writes under `GoldilocksBlake3V6ZkConfig`, which
`Profile.verifyBytesZkSingle` checks. Every keyed BLAKE3 evaluation (Merkle leaves and nodes, the
transcript, the proof-of-work search) is a query of the byte oracle `ByteAns`.

## Inputs

* `ProvingKey`: the public data fixed with the circuit (`SinglePublic`: the hiding key, its
  system, the activation bitmap and the log trace heights) and the salted tree of the fixed
  traces (their low-degree extensions and the key's salt tape).
* `HidingAlg`: the algebraic part of the prover, as functions of the challenges it has seen:
  the low-degree extensions of the stage-1 matrices (blinded main traces), of the stage-2
  matrices and the boundary mask (for `β`, `γ`), the intermediate accumulators, the quotient
  slices and the randomizer (for `β`, `γ`, `α`), the opened values (for `β`, `γ`, `α`, `ζ`), the
  codeword matrix of every folding round (row `p` of round `i` holds the `2 ^ a` values of the
  coset `p`, for the tensor schedule and the folding challenges of the earlier rounds), and the
  final polynomial. For an honest witness these are the committed polynomials of
  `HidingHeights` (columns, slices, randomizer, mask per height) evaluated on their LDE domains;
  that link is the content of `AlgRealizes` below.
* `HidingSalts`: the salt tapes of the stage-1, stage-2 and quotient trees and of every folding
  round.

## The prover

`hidingSingleProofO` (and `hidingSingleProofOf G`, the same computation against a fixed oracle
`G`, `run_hidingSingleProofO`):

1. commit the stage-1 matrices with the salted mixed-height scheme (`saltedCommitO`); absorb the
   first message of the single-proof transcript (`firstMsg`: sizes, bitmap, fixed commitment,
   stage-1 commitment, log heights, claims) into `v6ZkSingleInit`; squeeze `β`, `γ`;
2. commit the stage-2 matrices; absorb the commitment and the accumulators; squeeze `α`;
3. commit the quotient matrices; absorb the commitment; squeeze `ζ`;
4. open: the opened values give the opening claims `openingClaimsZk` and their claimed values;
   absorb them; sample the tensor batching schedule;
5. fold with the shipped arity schedule `scheduleOfShape`: in round `i` commit the codeword
   matrix (salted, extension rows), absorb, grind (`powO`) and check the witness, squeeze `β_i`;
6. absorb the final polynomial and the arities, grind, check, squeeze the query indices;
7. open every input batch at the shifted indices and every round matrix at its queried rows,
   with the honest hiding multi-proofs (`hidingProofO`), the sibling values being the entries of
   the queried row other than the query's own, in ascending order.

`hidingSingleProve` outputs `Wire.encodeZkSingle` of that proof.

## What is proved

* `run_hidingSingleProofO`, `run_hidingSingleProve`: against `G` the prover computes
  `hidingSingleProofOf G` and its bytes.
* In `HidingProverComplete.lean`: `stage1Commit_honest`, `stage2Commit_honest`,
  `quotientCommit_honest`, `commitPhaseCommits_honest`, `inputOpenings_honest`: the commitments,
  salts and paths are those of the salted trees over `saltedMats` of the committed matrices.
* `firstMessage_honest`, `lookupChallenges_honest`, `mainChallenges_honest`: the single-proof
  verifier derives, from the honest proof, the prover's `β`, `γ`, `α`, `ζ` and state.
* `transcriptFromTensorMulti_honest`: the verifier's FRI transcript on the honest opening proof
  gives the prover's tensor schedule, folding challenges, proof-of-work verdict and query
  indices.
* `inputChecks_honest`: from `PrunedComplete`, every input batch opening of the honest proof is
  accepted by the salted scheme of the single-proof verifier.

## Named obligations

* `AlgRealizes`: the algebraic part of the honest proof is the image of
  `HidingHeights.realView` (with the multi-arity FRI view) under a public map.
* `HidingSingleComplete`: the single-proof verifier accepts the honest proof.
-/

namespace Cryptix.CertiFRI.Zk.HidingProver

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec

/-- The cubic extension of Goldilocks. -/
abbrev Ext : Type := GoldilocksExt3

/-! ## The data of the prover -/

/-- The challenges of the STARK part of the transcript. -/
structure StarkChal where
  beta : Ext
  gamma : Ext
  alpha : Ext
  zeta : Ext

/-- The opened values of a hiding proof, as `Proof` stores them. -/
structure Opened where
  quotient : Array (Array (Array Ext))
  preprocessed : Array (Array (Array Ext))
  stage1 : Array (Array (Array Ext))
  stage2 : Array (Array (Array Ext))

/-- **The algebraic part of the honest prover**: what it commits to and opens, as functions of
the challenges it has seen. -/
structure HidingAlg where
  /-- The LDEs of the blinded main traces, one matrix per active circuit. -/
  stage1 : List (Matrix Goldilocks)
  /-- The LDEs of the blinded lookup traces and of the boundary mask, for `β`, `γ`. -/
  stage2 : Ext → Ext → List (Matrix Goldilocks)
  /-- The published intermediate accumulators, for `β`, `γ`. -/
  accs : Ext → Ext → Array Ext
  /-- The LDEs of the blinded quotient slices and of the randomizer, for `β`, `γ`, `α`. -/
  quotient : Ext → Ext → Ext → List (Matrix Goldilocks)
  /-- The opened values. -/
  opened : StarkChal → Opened
  /-- The codeword matrix of folding round `i`, for the tensor schedule and the folding
  challenges of the rounds before `i`. -/
  friRound : StarkChal → TensorSchedule Ext → Array Ext → ℕ → Matrix Ext
  /-- The coefficients of the final polynomial. -/
  finalPoly : StarkChal → TensorSchedule Ext → Array Ext → Array Ext

/-- The salt tapes of the prover. -/
structure HidingSalts where
  stage1 : SaltTape
  stage2 : SaltTape
  quotient : SaltTape
  fri : ℕ → SaltTape

/-- The proving key: the public data of the single proof and the salted tree of the fixed
traces. -/
structure ProvingKey where
  pub : SinglePublic
  fixed : List (Matrix Goldilocks)
  fixedSalt : SaltTape

/-! ## The deterministic run against a fixed oracle -/

section Pure

variable (G : DomainSep.KeyedInput → Digest)

/-- The single-proof challenger against `G`. -/
abbrev chalS : Challenger ChallengerState Goldilocks Ext Digest := chalOf .v6ZkSingle G

/-- The salted hasher of base rows of the single-proof domain, against `G`. -/
abbrev inH : MerkleHasher (Goldilocks ⊕ Wire.Salt) Digest :=
  saltedHasherOf .v6ZkSingle saltedEntriesBytes G

/-- The salted hasher of extension rows of the single-proof domain, against `G`. -/
abbrev friH : MerkleHasher (Ext ⊕ Wire.Salt) Digest :=
  saltedHasherOf .v6ZkSingle saltedExt3EntriesBytes G

/-- The witness the search `powO` finds against `G`. -/
def grindOf (fuel : ℕ) (s : ChallengerState) (bits : ℕ) : Goldilocks :=
  ((powO .v6ZkSingle bits fuel s).run G).1

/-- What the single-proof verifier absorbs before `β`, for the stage-1 commitment `c1`. -/
def firstMsg (pub : SinglePublic) (c1 : Digest) (claims : Claims) :
    List (Observation Goldilocks Ext Digest) :=
  shapeMessage pub.sys ++ activeMessage pub.active ++ fixedMessage pub.sys ++ [.digest c1]
    ++ pub.logDegrees.toList.map observeNat ++ claimsMessage claims

/-- The STARK part of the honest run. -/
structure StarkRun where
  stage1Commit : Digest
  stage2Commit : Digest
  quotientCommit : Digest
  accs : Array Ext
  ch : StarkChal
  /-- The state after `β`, `γ`. -/
  lookupState : ChallengerState
  /-- The state after `ζ`. -/
  state : ChallengerState

/-- **The STARK part of the honest run** against `G`. -/
def starkRun (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) :
    StarkRun :=
  let chal := chalS G
  let c1 := Merkle.root (inH G) (saltedMats alg.stage1 salts.stage1)
  let s1 := chal.observeAll (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1 claims)
  let lc := lookupChallenges chal s1
  let c2 := Merkle.root (inH G) (saltedMats (alg.stage2 lc.1 lc.2.1) salts.stage2)
  let accs := alg.accs lc.1 lc.2.1
  let alpha := chal.sampleExt (chal.observeAll lc.2.2 (.digest c2 :: accs.toList.map .ext))
  let c3 := Merkle.root (inH G) (saltedMats (alg.quotient lc.1 lc.2.1 alpha.1) salts.quotient)
  let zeta := chal.sampleExt (chal.observe alpha.2 (.digest c3))
  { stage1Commit := c1, stage2Commit := c2, quotientCommit := c3, accs,
    ch := ⟨lc.1, lc.2.1, alpha.1, zeta.1⟩, lookupState := lc.2.2, state := zeta.2 }

/-- The opening proof with nothing in it. -/
def emptyFri : FriProof Goldilocks Ext Digest Wire.HidingPaths Wire.HidingPaths :=
  ⟨#[], #[], #[], #[], #[], 0⟩

/-- The shard proof of a STARK run, its opened values and an opening proof. -/
def shardWith (pub : SinglePublic) (sr : StarkRun) (op : Opened)
    (fp : FriProof Goldilocks Ext Digest Wire.HidingPaths Wire.HidingPaths) :
    Wire.ZkShardProof where
  active := pub.active
  stage1Commit := sr.stage1Commit
  stage2Commit := sr.stage2Commit
  quotientCommit := sr.quotientCommit
  intermediateAccumulators := sr.accs
  logDegrees := pub.logDegrees
  quotientOpened := op.quotient
  preprocessedOpened := op.preprocessed
  stage1Opened := op.stage1
  stage2Opened := op.stage2
  openingProof := fp

/-- The opening claims of the honest run: those of `openingClaimsZk` at `ζ`. -/
def claimsOfRun (pub : SinglePublic) (sr : StarkRun) (op : Opened) :
    Array (CommitmentOpening Ext Digest) :=
  openingClaimsZk pub.sys (shardWith pub sr op emptyFri) sr.ch.zeta

/-- The committed matrices of the input batches, with their salt tapes, in the order of the
opening claims: stage 1, stage 2, quotient, and the fixed traces if the system has some. -/
def inputBatches (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) :
    List (List (Matrix Goldilocks) × SaltTape) :=
  [(alg.stage1, salts.stage1), (alg.stage2 ch.beta ch.gamma, salts.stage2),
    (alg.quotient ch.beta ch.gamma ch.alpha, salts.quotient)] ++
    match pk.pub.sys.preprocessedCommit with
    | some _ => [(pk.fixed, pk.fixedSalt)]
    | none => []

/-- Round `i` of the folding phase against `G`: commit to the codeword matrix of the round,
absorb the commitment, search a witness, check it, squeeze the folding challenge. -/
def friStep (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel : ℕ) (i : ℕ) (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    HonestProver.Run ChallengerState Goldilocks Ext Digest :=
  let chal := chalS G
  let commit := Merkle.root (friH G) (saltedMats [alg.friRound ch sched r.betas i] (salts.fri i))
  let s := chal.observe r.state (.digest commit)
  let witness := grindOf G fuel s bits
  let pow := chal.checkWitness s bits witness
  let beta := chal.sampleExt pow.2
  { state := beta.2
    commits := r.commits.push commit
    witnesses := r.witnesses.push witness
    betas := r.betas.push beta.1
    powOk := r.powOk && pow.1 }

/-- The folding phase after `i` rounds, from the state `s`. -/
def friRun (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel : ℕ) (s : ChallengerState) :
    ℕ → HonestProver.Run ChallengerState Goldilocks Ext Digest
  | 0 => { state := s, commits := #[], witnesses := #[], betas := #[], powOk := true }
  | i + 1 => friStep G alg salts ch sched bits fuel i (friRun alg salts ch sched bits fuel s i)

/-- The FRI part of the honest run. -/
structure FriRun where
  sched : TensorSchedule Ext
  rounds : HonestProver.Run ChallengerState Goldilocks Ext Digest
  finalPoly : Array Ext
  queryWitness : Goldilocks
  queryPowOk : Bool
  indices : Array ℕ

/-- **The FRI part of the honest run** against `G`, from the state `s` after `ζ`, for the
claims `claims`, folding with the shipped schedule. -/
def friOut (params : FriParams) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) : FriRun :=
  let chal := chalS G
  let shape := claimShape claims
  let arities := scheduleOfShape params shape
  let sched := TensorSchedule.sample chal (chal.observeAll s ((claimValues claims).toList.map .ext))
    (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
  let rr := friRun G alg salts ch sched.1 params.commitPowBits fuel sched.2 arities.length
  let fp := alg.finalPoly ch sched.1 rr.betas
  let sq := chal.observeAll rr.state (finalMessageMulti arities fp)
  let wq := grindOf G fuel sq params.queryPowBits
  let pq := chal.checkWitness sq params.queryPowBits wq
  { sched := sched.1, rounds := rr, finalPoly := fp, queryWitness := wq, queryPowOk := pq.1,
    indices := (chal.sampleIndices (logMaxHeight params.logBlowup shape) params.numQueries
      pq.2).toArray }

/-- The positions at which input batch `ms` is opened: the query indices shifted to its
tallest matrix. -/
def inputIdx (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (ms : List (Matrix Goldilocks)) : Array ℕ :=
  Array.ofFn (n := params.numQueries) fun t =>
    indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
      Merkle.maxLogHeight (dimsOf ms).toList)

/-- The values of a folded row other than the one at `pos`, in ascending order. -/
def siblingsAt (row : Array Ext) (a pos : ℕ) : Array Ext :=
  Array.ofFn (n := 2 ^ a - 1) fun j => row.getD (if j.val < pos then j.val else j.val + 1) 0

/-- The opening of input batch `(ms, salt)` at the query indices. -/
def inputOpening (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) : BatchOpening Goldilocks Wire.HidingPaths where
  openedValues := (inputIdx params shape indices b.1).map (rowsAt b.1)
  openingProof := hidingProofOf (inH G) b.1 b.2 (inputIdx params shape indices b.1)

/-- The round matrix of round `i` of a folding phase: the one committed in that round. -/
def roundMatrix (alg : HidingAlg) (ch : StarkChal) (fr : FriRun) (bits fuel : ℕ)
    (salts : HidingSalts) (s : ChallengerState) (i : ℕ) : Matrix Ext :=
  alg.friRound ch fr.sched (friRun G alg salts ch fr.sched bits fuel s i).betas i

/-- The opening of folding round `i` with the matrix `M`, at the query indices `indices`,
under the schedule `arities`. -/
def roundOpening (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts) (indices : Array ℕ)
    (M : Matrix Ext) (i : ℕ) : CommitPhaseStep Ext Wire.HidingPaths where
  logArity := arities.getD i 1
  siblingValues := Array.ofFn (n := numQueries) fun t =>
    siblingsAt (M.row (indices.getD t.val 0 >>> cumLogArity arities (i + 1))) (arities.getD i 1)
      ((indices.getD t.val 0 >>> cumLogArity arities i) % 2 ^ arities.getD i 1)
  openingProof := hidingProofOf (friH G) [M] (salts.fri i)
    (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> cumLogArity arities (i + 1))

/-- **The honest single proof** against `G`. -/
def hidingSingleProofOf (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) : Wire.ZkShardProof :=
  let sr := starkRun G pk alg salts claims
  let op := alg.opened sr.ch
  let cl := claimsOfRun pk.pub sr op
  let params := pk.pub.sys.fri
  let shape := claimShape cl
  let arities := scheduleOfShape params shape
  let fr := friOut G params alg salts sr.ch fuel cl sr.state
  let s0 := (TensorSchedule.sample (chalS G)
    ((chalS G).observeAll sr.state ((claimValues cl).toList.map .ext)) (maxWidth shape)
    (maxOpeningsPerHeight params.logBlowup shape)).2
  shardWith pk.pub sr op
    { commitPhaseCommits := fr.rounds.commits
      commitPowWitnesses := fr.rounds.witnesses
      inputOpenings := ((inputBatches pk alg salts sr.ch).map
        (inputOpening G params shape fr.indices)).toArray
      commitPhaseOpenings := ((List.range arities.length).map fun i =>
        roundOpening G params.numQueries arities salts fr.indices
          (roundMatrix G alg sr.ch fr params.commitPowBits fuel salts s0 i) i).toArray
      finalPoly := fr.finalPoly
      queryPowWitness := fr.queryWitness }

end Pure

/-! ## The prover through the oracle -/

section Oracle

/-- Absorb a list of values into a challenger state. -/
def obs3 (s : ChallengerState) (obs : List (Observation Goldilocks Ext Digest)) :
    ChallengerState :=
  obs.foldl ChallengerState.observe3 s

/-- The STARK part of the honest run, through the oracle. -/
def starkRunO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) :
    OracleComp ByteAns StarkRun :=
  (saltedCommitO .v6ZkSingle saltedEntriesBytes alg.stage1 salts.stage1).bind fun c1 =>
  (lookupChallengesO .v6ZkSingle
    (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1 claims))).bind fun lc =>
  (saltedCommitO .v6ZkSingle saltedEntriesBytes (alg.stage2 lc.1 lc.2.1) salts.stage2).bind
    fun c2 =>
  (sampleExt3O .v6ZkSingle
    (obs3 lc.2.2 (.digest c2 :: (alg.accs lc.1 lc.2.1).toList.map .ext))).bind fun alpha =>
  (saltedCommitO .v6ZkSingle saltedEntriesBytes (alg.quotient lc.1 lc.2.1 alpha.1)
    salts.quotient).bind fun c3 =>
  (sampleExt3O .v6ZkSingle (alpha.2.observe3 (.digest c3))).bind fun zeta =>
  .pure
    { stage1Commit := c1, stage2Commit := c2, quotientCommit := c3,
      accs := alg.accs lc.1 lc.2.1, ch := ⟨lc.1, lc.2.1, alpha.1, zeta.1⟩,
      lookupState := lc.2.2, state := zeta.2 }

/-- Round `i` of the folding phase, through the oracle. -/
def friStepO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (i : ℕ)
    (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    OracleComp ByteAns (HonestProver.Run ChallengerState Goldilocks Ext Digest) :=
  (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes [alg.friRound ch sched r.betas i]
    (salts.fri i)).bind fun commit =>
  (powCheckO .v6ZkSingle bits fuel (r.state.observe3 (.digest commit))).bind fun pw =>
  (sampleExt3O .v6ZkSingle pw.2.2).bind fun beta =>
  .pure { state := beta.2
          commits := r.commits.push commit
          witnesses := r.witnesses.push pw.1
          betas := r.betas.push beta.1
          powOk := r.powOk && pw.2.1 }

/-- The folding phase after `i` rounds, through the oracle. -/
def friRunO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel : ℕ) (s : ChallengerState) :
    ℕ → OracleComp ByteAns (HonestProver.Run ChallengerState Goldilocks Ext Digest)
  | 0 => .pure { state := s, commits := #[], witnesses := #[], betas := #[], powOk := true }
  | i + 1 => (friRunO alg salts ch sched bits fuel s i).bind
      (friStepO alg salts ch sched bits fuel i)

/-- The FRI part of the honest run, through the oracle. -/
def friOutO (params : FriParams) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    OracleComp ByteAns FriRun :=
  let shape := claimShape claims
  let arities := scheduleOfShape params shape
  (scheduleO .v6ZkSingle (obs3 s ((claimValues claims).toList.map .ext))
    (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)).bind fun sched =>
  (friRunO alg salts ch sched.1 params.commitPowBits fuel sched.2 arities.length).bind fun rr =>
  (powCheckO .v6ZkSingle params.queryPowBits fuel
    (obs3 rr.state (finalMessageMulti arities (alg.finalPoly ch sched.1 rr.betas)))).bind
    fun pq =>
  (sampleIndicesO .v6ZkSingle (logMaxHeight params.logBlowup shape) params.numQueries
    pq.2.2).bind fun idx =>
  .pure
    { sched := sched.1, rounds := rr, finalPoly := alg.finalPoly ch sched.1 rr.betas,
      queryWitness := pq.1, queryPowOk := pq.2.1, indices := idx.toArray }

/-- The opening of input batch `(ms, salt)`, through the oracle. -/
def inputOpeningO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) :
    OracleComp ByteAns (BatchOpening Goldilocks Wire.HidingPaths) :=
  (hidingProofO .v6ZkSingle saltedEntriesBytes b.1 b.2 (inputIdx params shape indices b.1)).bind
    fun pf => .pure
      { openedValues := (inputIdx params shape indices b.1).map (rowsAt b.1),
        openingProof := pf }

/-- The opening of folding round `i`, through the oracle. -/
def roundOpeningO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) :
    OracleComp ByteAns (CommitPhaseStep Ext Wire.HidingPaths) :=
  (hidingProofO .v6ZkSingle saltedExt3EntriesBytes [M] (salts.fri i)
    (Array.ofFn (n := numQueries) fun t =>
      indices.getD t.val 0 >>> cumLogArity arities (i + 1))).bind fun pf => .pure
      { logArity := arities.getD i 1
        siblingValues := Array.ofFn (n := numQueries) fun t =>
          siblingsAt (M.row (indices.getD t.val 0 >>> cumLogArity arities (i + 1)))
            (arities.getD i 1)
            ((indices.getD t.val 0 >>> cumLogArity arities i) % 2 ^ arities.getD i 1)
        openingProof := pf }

/-- **The honest single proof, through the oracle.** -/
def hidingSingleProofO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) : OracleComp ByteAns Wire.ZkShardProof :=
  (starkRunO pk alg salts claims).bind fun sr =>
  let op := alg.opened sr.ch
  let cl := claimsOfRun pk.pub sr op
  let params := pk.pub.sys.fri
  let shape := claimShape cl
  let arities := scheduleOfShape params shape
  (friOutO params alg salts sr.ch fuel cl sr.state).bind fun fr =>
  (scheduleO .v6ZkSingle (obs3 sr.state ((claimValues cl).toList.map .ext)) (maxWidth shape)
    (maxOpeningsPerHeight params.logBlowup shape)).bind fun sch =>
  (mapO (inputOpeningO params shape fr.indices) (inputBatches pk alg salts sr.ch)).bind fun ins =>
  (mapO (fun i => (friRunO alg salts sr.ch fr.sched params.commitPowBits fuel sch.2 i).bind
      fun rr => roundOpeningO params.numQueries arities salts fr.indices
        (alg.friRound sr.ch fr.sched rr.betas i) i)
    (List.range arities.length)).bind fun rounds =>
  .pure (shardWith pk.pub sr op
    { commitPhaseCommits := fr.rounds.commits
      commitPowWitnesses := fr.rounds.witnesses
      inputOpenings := ins.toArray
      commitPhaseOpenings := rounds.toArray
      finalPoly := fr.finalPoly
      queryPowWitness := fr.queryWitness })

/-- **The oracle-level honest prover of hiding single proofs**: the bytes of the honest single
proof (`Wire.encodeZkSingle`), every hash a query of the byte oracle. -/
def hidingSingleProve (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) : OracleComp ByteAns ByteArray :=
  (hidingSingleProofO pk alg salts claims fuel).bind fun p => .pure (Wire.encodeZkSingle p)

end Oracle

/-! ## The runs against a fixed oracle -/

section Runs

variable (G : DomainSep.KeyedInput → Digest)

theorem observeAll_chalS (s : ChallengerState) (obs : List (Observation Goldilocks Ext Digest)) :
    (chalS G).observeAll s obs = obs3 s obs := rfl

theorem run_starkRunO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) : (starkRunO pk alg salts claims).run G = starkRun G pk alg salts claims := by
  simp only [starkRunO, OracleComp.run_bind, run_saltedCommitO, run_lookupChallengesO,
    run_sampleExt3O, OracleComp.run_pure, starkRun, observeAll_chalS]
  rfl

theorem run_friStepO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    (friStepO alg salts ch sched bits fuel i r).run G =
      friStep G alg salts ch sched bits fuel i r := by
  simp only [friStepO, OracleComp.run_bind, run_saltedCommitO, run_powCheckO, run_sampleExt3O,
    OracleComp.run_pure, friStep]
  rfl

theorem run_friRunO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) :
    ∀ i, (friRunO alg salts ch sched bits fuel s i).run G =
      friRun G alg salts ch sched bits fuel s i
  | 0 => rfl
  | i + 1 => by
    simp only [friRunO, OracleComp.run_bind, run_friRunO alg salts ch sched bits fuel s i,
      run_friStepO, friRun]

theorem run_friOutO (params : FriParams) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest))
    (s : ChallengerState) :
    (friOutO params alg salts ch fuel claims s).run G =
      friOut G params alg salts ch fuel claims s := by
  simp only [friOutO, OracleComp.run_bind, run_scheduleO, run_friRunO, run_powCheckO,
    run_sampleIndicesO, OracleComp.run_pure, friOut, observeAll_chalS]
  rfl

theorem run_inputOpeningO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) :
    (inputOpeningO params shape indices b).run G = inputOpening G params shape indices b := by
  simp only [inputOpeningO, OracleComp.run_bind, run_hidingProofO, OracleComp.run_pure,
    inputOpening]

theorem run_roundOpeningO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) :
    (roundOpeningO numQueries arities salts indices M i).run G =
      roundOpening G numQueries arities salts indices M i := by
  simp only [roundOpeningO, OracleComp.run_bind, run_hidingProofO, OracleComp.run_pure,
    roundOpening]

/-- **The oracle prover against `G`** computes the honest single proof `hidingSingleProofOf G`. -/
theorem run_hidingSingleProofO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) :
    (hidingSingleProofO pk alg salts claims fuel).run G =
      hidingSingleProofOf G pk alg salts claims fuel := by
  simp only [hidingSingleProofO, OracleComp.run_bind, run_starkRunO, run_friOutO, run_scheduleO,
    run_mapO, run_inputOpeningO, run_friRunO, run_roundOpeningO, OracleComp.run_pure,
    hidingSingleProofOf, observeAll_chalS, roundMatrix]

/-- **The bytes of the oracle prover against `G`** are those of `hidingSingleProofOf G`. -/
theorem run_hidingSingleProve (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) :
    (hidingSingleProve pk alg salts claims fuel).run G =
      Wire.encodeZkSingle (hidingSingleProofOf G pk alg salts claims fuel) := by
  simp only [hidingSingleProve, OracleComp.run_bind, run_hidingSingleProofO, OracleComp.run_pure]

end Runs

end Cryptix.CertiFRI.Zk.HidingProver
