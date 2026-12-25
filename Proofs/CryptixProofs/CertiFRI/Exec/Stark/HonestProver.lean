import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.FixedKey
import CryptixProofs.CertiFRI.Exec.HonestMmcs
import CryptixProofs.CertiFRI.Exec.HonestProver

/-!
# An honest prover for the pinned batch STARK

This file defines, as a mathematical function, the batch proof under stage-1 pinning that an
honest prover sends (`honestPinnedBatch`), for a key whose fixed traces are `T`. Nothing here is a
program: values of the model field `K` are sent as chosen representatives (`rep`, `baseOf`), and
no prover implementation is certified.

## The prover's polynomials

The prover is parametric in the polynomials it commits to (`ShardPolys`): for every active
position of a shard, the columns of its main trace, and, as functions of the lookup challenges
`β`, `γ` and of the constraint challenge `α`, the columns of its lookup trace, the lookup sum
leaving it and the coordinate columns of its quotient. `Exec/Stark/HonestColumns.lean` supplies
the honest ones: the interpolants of the main trace, the running lookup sums of
`Theory/Stark/LogupHonest.lean` and the quotient of `Theory/Stark/QuotientHonest.lean`. The
columns of the fixed traces are the interpolants of `T` (`fixedInterp`).

## The opening proof

The prover of the opening proof is an input as well (`PcsProver`): any prover whose proofs of
honest statements the opening check accepts. `Exec/HonestTensor.lean` gives the honest
tensor-batched provers, with binary and with variable-arity folding.

## The run

The prover runs the challenger as the pinned verifier does (`Cryptix/CertiFRI/Stark/Pinned.lean`):

1. it commits to the low-degree extensions of the main traces of each shard (`stage1Mats`) and
   publishes the headers; the preamble is the headers and the messages of the batch;
2. it squeezes `z₀` after `batchFirstMessage`, and sends the values at `z₀` of the fixed and main
   columns of every active circuit (`honestPins`);
3. it squeezes `β`, `γ` after absorbing them;
4. in every shard, from the shared state after absorbing the shard's position: it commits to the
   lookup traces (`stage2Mats`), sends the lookup sums leaving the circuits, squeezes `α`, commits
   to the quotients (`quotientMats`), squeezes `ζ`, sends the values of the columns at `ζ` and at
   its successor (at `ζ` for the quotient and for the fixed trace of an inactive circuit), and
   proves the opening claims with the opening prover from the state after `ζ`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## The witness -/

/-- What the prover of one shard is given: the circuits it activates, their log trace heights,
the main trace of each active position (`main pos r` is row `r`) and the public claims. -/
structure ShardWitness (F : Type) where
  /-- The activation bitmap. -/
  active : Array Bool
  /-- The log trace height of each active circuit, in active order. -/
  logDegrees : Array ℕ
  /-- Row `r` of the main trace of the active circuit at position `pos`. -/
  main : ℕ → ℕ → Array F
  /-- The public claims of the shard. -/
  claims : Array (Array F)

/-- What the prover of a batch is given: one witness per shard and the messages of the batch. -/
structure BatchWitness (F : Type) where
  /-- The witnesses of the shards. -/
  shards : Array (ShardWitness F)
  /-- The messages of the batch. -/
  messages : Array (BatchMessage F)

/-! ## The polynomials of a shard -/

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- The polynomials the prover of one shard commits to, by active position and column. The
lookup traces and the lookup sums depend on the lookup challenges `β`, `γ` and on the lookup sum
`acc` entering the first circuit; the quotients also on the constraint challenge `α`. -/
structure ShardPolys (K : Type) [Field K] where
  /-- Column `col` of the main trace at position `pos`. -/
  main : ℕ → ℕ → K[X]
  /-- Column `col` of the lookup trace at position `pos`. -/
  stage2 : K → K → K → ℕ → ℕ → K[X]
  /-- The lookup sum leaving the circuit at position `pos`. -/
  accOut : K → K → K → ℕ → K
  /-- Coordinate column `col` of the quotient at position `pos`. -/
  quotient : K → K → K → K → ℕ → ℕ → K[X]

/-- The lookup sum entering the circuit at position `pos`: `acc` for the first, the sum leaving
the previous one otherwise. -/
def ShardPolys.accIn (P : ShardPolys K) (β γ acc : K) (pos : ℕ) : K :=
  if pos = 0 then acc else P.accOut β γ acc (pos - 1)

/-! ## Matrices -/

variable (M : StarkModel F EF K)

/-- The low-degree extension of columns, as a committed matrix over the base field: `2 ^ (k + lb)`
rows, row `j` holding representatives of the values of the columns at the point of index `j` of
the coset (`StarkModel.cosetPoint`). -/
noncomputable def ldeMatrix (lb k width : ℕ) (cols : ℕ → K[X]) : Merkle.Matrix F where
  logHeight := k + lb
  width := width
  row j := Array.ofFn fun c : Fin width => baseOf M ((cols c).eval (M.cosetPoint (k + lb) j))

/-- The values of columns at a point, as representatives in the extension field. -/
noncomputable def openRow (width : ℕ) (cols : ℕ → K[X]) (x : K) : Array EF :=
  Array.ofFn fun c : Fin width => rep M ((cols c).eval x)

variable (sys : System F D) (T : FixedTrace F)

/-- The circuit at active position `pos` of a bitmap. -/
def circuitAt (active : Array Bool) (pos : ℕ) : ℕ := (activeIndices active).getD pos 0

/-- The matrices of the main traces of a shard, in active order. -/
noncomputable def stage1Mats (w : ShardWitness F) (P : ShardPolys K) : List (Merkle.Matrix F) :=
  (activeIndices w.active).zipIdx.map fun (ci, pos) =>
    ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD pos 0)
      (sys.circuits.getD ci default).mainWidth (P.main pos)

/-- The matrices of the lookup traces of a shard, in active order. -/
noncomputable def stage2Mats (w : ShardWitness F) (P : ShardPolys K) (β γ acc : K) :
    List (Merkle.Matrix F) :=
  (activeIndices w.active).zipIdx.map fun (ci, pos) =>
    ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD pos 0)
      (sys.circuits.getD ci default).stage2Width (P.stage2 β γ acc pos)

/-- The matrices of the quotients of a shard, in active order. -/
noncomputable def quotientMats (w : ShardWitness F) (P : ShardPolys K) (β γ acc α : K) :
    List (Merkle.Matrix F) :=
  (activeIndices w.active).zipIdx.map fun (ci, pos) =>
    ldeMatrix M sys.fri.logBlowup (w.logDegrees.getD pos 0)
      ((sys.circuits.getD ci default).quotientDegree * ExtensionOps.degree (F := F) (EF := EF))
      (P.quotient β γ acc α pos)

/-- The circuits with a fixed trace, in the order of their positions under the commitment. -/
def fixedCircuits : List ℕ :=
  (List.range sys.circuits.size).filter fun ci => (sys.preprocessedIndices.getD ci none).isSome

/-- The polynomial of fixed column `col` of circuit `ci`: the interpolant of its fixed trace if it
has one, zero otherwise. -/
noncomputable def fixedCol (ci col : ℕ) : K[X] :=
  if (sys.preprocessedIndices.getD ci none).isSome then fixedInterp M T ci col else 0

/-! ## The committed data of a shard, for the opening proof -/

/-- **What stands behind the commitments of a shard**, for the opening proof: batch `0` the
main traces, `1` the lookup traces, `2` the quotients, `3` the fixed traces, each by matrix
position, with the rows of the committed matrices. -/
noncomputable def shardCommitted (w : ShardWitness F) (P : ShardPolys K) (β γ acc α : K) :
    Committed F K where
  poly b mi col :=
    match b with
    | 0 => P.main mi col
    | 1 => P.stage2 β γ acc mi col
    | 2 => P.quotient β γ acc α mi col
    | _ => fixedCol M sys T ((fixedCircuits sys).getD mi 0) col
  row b mi :=
    match b with
    | 0 => ((stage1Mats M sys w P).getD mi ⟨0, 0, fun _ => #[]⟩).row
    | 1 => ((stage2Mats M sys w P β γ acc).getD mi ⟨0, 0, fun _ => #[]⟩).row
    | 2 => ((quotientMats M sys w P β γ acc α).getD mi ⟨0, 0, fun _ => #[]⟩).row
    | _ => ((fixedMatsF M sys T).getD mi ⟨0, 0, fun _ => #[]⟩).row

/-! ## The opening prover -/

/-- **A prover of the opening proof** for the opening check `check` (the pinned verifier's
`verifyClaimsFromTensor` or `verifyClaimsFromTensorMultiArity`): from the challenger state after
`ζ`, the parameters, the committed data and the claims, a proof. It must be complete: on claims
that are honest for the committed data (`HonestStatement`) and have the shape the opening proof
requires (`StatementShape`, every batch has a matrix, the rows have the widths of their matrices,
the claims have uniform widths and their commitments are the commitments of the input scheme `inH`
to the committed matrices), the check accepts its proof, provided the condition `pre` holds at the
state, parameters, committed data and claims of the call. By default there is no condition; a
prover whose proof of work is a search that may fail takes the success of the search as `pre`. -/
structure PcsProver {IP CP : Type}
    (commitIn : List (Merkle.Matrix F) → D)
    (check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool) where
  /-- The proof. -/
  prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) → FriProof F EF D IP CP
  /-- The condition under which a call is complete. -/
  pre : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) → Prop := fun _ _ _ _ => True
  /-- Completeness. -/
  complete : ∀ (s : σ) (params : FriParams) (w : Committed F K)
    (claims : Array (CommitmentOpening EF D))
    (hlog : logMaxHeight params.logBlowup (claimShape claims) ≤ TwoAdicOps.twoAdicity (F := F)),
    HonestStatement M.toFieldModel params (claimShape claims)
        (M.wellFormed params (claimShape claims) hlog) w (claimPoints claims)
        (claimValues claims) →
      StatementShape F params (claimShape claims) (claimPoints claims) (claimValues claims) →
      (∀ mats ∈ claimShape claims, mats ≠ []) →
      (∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
        (claimShape claims)[b]? = some mats → mats[mi]? = some ms →
          ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width) →
      widthsUniform claims = true →
      claims.map (·.commitment) = Array.ofFn (n := (claimShape claims).length) (fun b =>
        commitIn (HonestProver.inputMatrices params (claimShape claims) w b.val)) →
      pre s params w claims →
      check s params claims (prove s params w claims) = true

/-! ## The proof of one shard -/

section Shard

variable (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)

/-- The opened rows of the fixed traces of a shard, one entry per circuit with a fixed trace: at
`ζ` and its successor for an active circuit, at `ζ` alone for an inactive one. -/
noncomputable def fixedOpened (w : ShardWitness F) (ζ : K) : Array (Array (Array EF)) :=
  ((fixedCircuits sys).map fun ci =>
    let width := (sys.circuits.getD ci default).preprocessedWidth
    match (activeIndices w.active).idxOf? ci with
    | some pos =>
      #[openRow M width (fixedCol M sys T ci) ζ,
        openRow M width (fixedCol M sys T ci) (ζ * M.gen (w.logDegrees.getD pos 0))]
    | none => #[openRow M width (fixedCol M sys T ci) ζ]).toArray

/-- **The proof of a shard, but for its opening proof** `op`: the commitments, the lookup sums
leaving the circuits, the log trace heights and the opened values at `ζ` (`zK` in the model), for
the lookup challenges `βK`, `γK`, the lookup sum `acc` of the claims and the constraint challenge
`αK`. -/
noncomputable def shardSkeleton {IP CP : Type} (w : ShardWitness F) (P : ShardPolys K)
    (βK γK acc αK zK : K) (stage2 quot : D) (op : FriProof F EF D IP CP) : Proof F EF D IP CP where
  active := w.active
  stage1Commit := commitIn (stage1Mats M sys w P)
  stage2Commit := stage2
  quotientCommit := quot
  intermediateAccumulators :=
    ((activeIndices w.active).zipIdx.map fun p => rep M (P.accOut βK γK acc p.2)).toArray
  logDegrees := w.logDegrees
  quotientOpened := ((activeIndices w.active).zipIdx.map fun (ci, pos) =>
    #[openRow M ((sys.circuits.getD ci default).quotientDegree *
        ExtensionOps.degree (F := F) (EF := EF)) (P.quotient βK γK acc αK pos) zK]).toArray
  preprocessedOpened := fixedOpened M sys T w zK
  stage1Opened := ((activeIndices w.active).zipIdx.map fun (ci, pos) =>
    #[openRow M (sys.circuits.getD ci default).mainWidth (P.main pos) zK,
      openRow M (sys.circuits.getD ci default).mainWidth (P.main pos)
        (zK * M.gen (w.logDegrees.getD pos 0))]).toArray
  stage2Opened := ((activeIndices w.active).zipIdx.map fun (ci, pos) =>
    #[openRow M (sys.circuits.getD ci default).stage2Width (P.stage2 βK γK acc pos) zK,
      openRow M (sys.circuits.getD ci default).stage2Width (P.stage2 βK γK acc pos)
        (zK * M.gen (w.logDegrees.getD pos 0))]).toArray
  openingProof := op

/-- An opening proof with nothing in it. -/
def emptyFriProof : FriProof F EF D Unit Unit := ⟨#[], #[], #[], #[], #[], 0⟩

/-- **The proof of one shard** under pinning, from the challenger state `s` after the shard's
position is absorbed, with the lookup challenges `β`, `γ`, the pinning point `z0` and the pinned
values `pins` of the shard, and the opening prover `prove`. -/
noncomputable def honestShardProof {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (s : σ) (β γ z0 : EF) (pins : Array (Array EF)) :
    Proof F EF D IP CP :=
  let βK := M.ext.toModel β
  let γK := M.ext.toModel γ
  let acc := M.ext.toModel (claimsAccumulator β γ w.claims).2
  let stage2 := commitIn (stage2Mats M sys w P βK γK acc)
  let accs : Array EF :=
    ((activeIndices w.active).zipIdx.map fun p => rep M (P.accOut βK γK acc p.2)).toArray
  let a := chal.sampleExt (chal.observeAll s (.digest stage2 :: accs.toList.map .ext))
  let αK := M.ext.toModel a.1
  let quot := commitIn (quotientMats M sys w P βK γK acc αK)
  let z := chal.sampleExt (chal.observe a.2 (.digest quot))
  let zK := M.ext.toModel z.1
  shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot
    (prove z.2 sys.fri (shardCommitted M sys T w P βK γK acc αK)
      (openingClaimsPinned sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot emptyFriProof)
        z.1 z0 pins))

end Shard

/-! ## The batch -/

section Batch

variable (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)

/-- The witness of shard `h`; an empty one past the last. -/
def BatchWitness.shardAt (bw : BatchWitness F) (h : ℕ) : ShardWitness F :=
  bw.shards.getD h ⟨#[], #[], fun _ _ => #[], #[]⟩

/-- The header of a shard: its bitmap, the commitment to its main traces, its log trace heights
and its claims. -/
noncomputable def honestHeader (w : ShardWitness F) (P : ShardPolys K) : ShardHeader F D :=
  ⟨w.active, commitIn (stage1Mats M sys w P), w.logDegrees, w.claims⟩

/-- The preamble of the batch: one header per shard, and the messages. -/
noncomputable def honestPreamble (bw : BatchWitness F) (P : ℕ → ShardPolys K) :
    BatchPreamble F D :=
  ⟨Array.ofFn (n := bw.shards.size) fun h =>
      honestHeader M sys commitIn (bw.shardAt h.val) (P h.val), bw.messages⟩

/-- The values at `z0` the prover of a shard sends: for every active circuit, its fixed columns
(if it has a fixed trace) and then its main columns. -/
noncomputable def honestPins (w : ShardWitness F) (P : ShardPolys K) (z0 : K) : Array (Array EF) :=
  ((activeIndices w.active).zipIdx.map fun (ci, pos) =>
    openRow M (pinnedFixedWidth sys ci) (fixedCol M sys T ci) z0
      ++ openRow M (sys.circuits.getD ci default).mainWidth (P.main pos) z0).toArray

/-- The pinning point of the honest run, with the state after it. -/
noncomputable def honestZ0 (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) : EF × σ :=
  chal.sampleExt (chal.observeAll init (batchFirstMessage sys (honestPreamble M sys commitIn bw P)))

/-- The values at `z₀` of the honest run. -/
noncomputable def honestPinned (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) :
    Array (Array (Array EF)) :=
  Array.ofFn (n := bw.shards.size) fun h =>
    honestPins M sys T (bw.shardAt h.val) (P h.val)
      (M.ext.toModel (honestZ0 M sys commitIn chal bw P init).1)

/-- The lookup challenges `β`, `γ` of the honest run, with the state after them. -/
noncomputable def honestLookup (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) :
    EF × EF × σ :=
  lookupChallenges chal (chal.observeAll (honestZ0 M sys commitIn chal bw P init).2
    (pinnedMessage (honestPinned M sys T commitIn chal bw P init)))

/-- The state from which shard `h` of the honest run is checked: after `β`, `γ` and the shard's
position. -/
noncomputable def honestShardState (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ)
    (h : ℕ) : σ :=
  chal.observe (honestLookup M sys T commitIn chal bw P init).2.2 (observeNat h)

/-- The proof of shard `h` of the honest run. -/
noncomputable def honestShard {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) (h : ℕ) : Proof F EF D IP CP :=
  honestShardProof M sys T commitIn chal prove (bw.shardAt h) (P h)
    (honestShardState M sys T commitIn chal bw P init h)
    (honestLookup M sys T commitIn chal bw P init).1
    (honestLookup M sys T commitIn chal bw P init).2.1
    (honestZ0 M sys commitIn chal bw P init).1
    (honestPins M sys T (bw.shardAt h) (P h) (M.ext.toModel (honestZ0 M sys commitIn chal bw P init).1))

/-- The out-of-domain point of shard `h` of the honest run, as the verifier derives it. -/
noncomputable def honestZeta {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) (h : ℕ) : EF :=
  (mainChallenges chal (honestShardState M sys T commitIn chal bw P init h)
    (honestShard M sys T commitIn chal prove bw P init h)).zeta



/-- **The batch proof of the honest prover under stage-1 pinning**, from the challenger state
`init`, for the batch witness `bw` with the polynomials `P h` of shard `h`, the commitment
`commitIn` of the input scheme and the opening prover `prove`. -/
noncomputable def honestPinnedBatch {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) : PinnedBatchProof F EF D IP CP where
  batch :=
    { preamble := honestPreamble M sys commitIn bw P
      proofs := Array.ofFn (n := bw.shards.size) fun h =>
        honestShard M sys T commitIn chal prove bw P init h.val }
  pinned := honestPinned M sys T commitIn chal bw P init


end Batch

end Cryptix.CertiFRI.Exec.Stark
