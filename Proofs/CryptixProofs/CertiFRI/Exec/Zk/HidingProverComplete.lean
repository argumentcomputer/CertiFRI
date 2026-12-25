import CryptixProofs.CertiFRI.Exec.Zk.HidingProver
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsFri

/-!
# The honest hiding single prover: transcript, commitments, decomposition, completeness

For the honest single proof `p = hidingSingleProofOf G pk alg salts claims fuel`
(`Exec/Zk/HidingProver.lean`):

## Proved

* **Commitments are salted trees** (`stage1Commit_honest`, `stage2Commit_honest`,
  `quotientCommit_honest`, `commitPhaseCommits_honest`, `inputOpenings_honest`): every commitment
  of `p` is the root, under the salted hasher of `G`, of the tree over `saltedMats` of the
  committed matrices and their salt tape; every input opening holds the rows of those matrices at
  the shifted query indices and the honest hiding multi-proof (salts of the queried nodes, pruned
  sibling digests).
* **The verifier derives the prover's challenges**: `firstMessage_honest`,
  `lookupChallenges_honest`, `mainChallenges_honest` (the STARK part, `β`, `γ`, `α`, `ζ`),
  `openingClaimsZk_honest` (the opening claims), and `transcriptFromTensorMulti_honest` (the FRI
  part: tensor schedule, folding challenges, proof-of-work verdict, query indices).
* **Input openings are accepted** (`inputChecks_honest`): from `PrunedComplete`, for committed
  batches whose dimensions are those of the claims.
* **The verifier's verdict at the prover's challenges** (`verifyTensorMultiArityZk_honest`): the
  single-proof verifier on `p` is the conjunction of its checks evaluated at the challenges the
  prover sampled.

## Named obligations

* `AlgRealizes`: the algebraic part of `p` (`algPartOf`: opened values, accumulators, opened
  input rows, sibling values, final polynomial) is the image of `HidingHeights.realView` with a
  FRI view map under a public map `pub`, which sees the challenges and the view, not the witness
  or the randomness.
* `HidingSingleComplete`: the single check of the profile accepts `p`.
* `FriQueriesHonest`, `StarkChecksHonest`: the algebraic checks at the prover's challenges (the
  query checks and the folding-round commitment checks of the FRI verifier; the shape,
  accumulator, `ζ` and constraint checks). `hidingSingleComplete_of` derives
  `HidingSingleComplete` from them, `PrunedComplete`, `ClaimsCommitmentsHonest` (the claims
  commit to the salted roots of the batches; by definition for stage 1, stage 2 and the
  quotient, a property of the key for the fixed traces) and the shape of the committed batches.
-/

namespace Cryptix.CertiFRI.Zk.HidingProver

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec

/-! ## Abbreviations for the honest run -/

section Abbrev

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- The opening claims of the honest run. -/
abbrev honestClaims : Array (CommitmentOpening Ext Digest) :=
  claimsOfRun pk.pub (starkRun G pk alg salts claims)
    (alg.opened (starkRun G pk alg salts claims).ch)

/-- The FRI part of the honest run. -/
abbrev honestFri : FriRun :=
  friOut G pk.pub.sys.fri alg salts (starkRun G pk alg salts claims).ch fuel
    (honestClaims G pk alg salts claims) (starkRun G pk alg salts claims).state

/-- The state after the tensor schedule of the honest run. -/
abbrev honestSchedState : ChallengerState :=
  (TensorSchedule.sample (chalS G)
    ((chalS G).observeAll (starkRun G pk alg salts claims).state
      ((claimValues (honestClaims G pk alg salts claims)).toList.map .ext))
    (maxWidth (claimShape (honestClaims G pk alg salts claims)))
    (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (claimShape (honestClaims G pk alg salts claims)))).2

/-- The shipped arity schedule of the honest run. -/
abbrev honestArities : List ℕ :=
  scheduleOfShape pk.pub.sys.fri (claimShape (honestClaims G pk alg salts claims))

end Abbrev

/-! ## The commitments are salted trees -/

section Commitments

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

theorem active_honest : (hidingSingleProofOf G pk alg salts claims fuel).active = pk.pub.active :=
  rfl

theorem logDegrees_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).logDegrees = pk.pub.logDegrees := rfl

/-- The stage-1 commitment is the root of the salted tree of the stage-1 matrices. -/
theorem stage1Commit_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).stage1Commit =
      Merkle.root (inH G) (saltedMats alg.stage1 salts.stage1) := rfl

/-- The stage-2 commitment is the root of the salted tree of the stage-2 matrices at the
prover's `β`, `γ`. -/
theorem stage2Commit_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).stage2Commit =
      Merkle.root (inH G) (saltedMats (alg.stage2 (starkRun G pk alg salts claims).ch.beta
        (starkRun G pk alg salts claims).ch.gamma) salts.stage2) := rfl

/-- The quotient commitment is the root of the salted tree of the quotient matrices (slices and
randomizer) at the prover's `β`, `γ`, `α`. -/
theorem quotientCommit_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).quotientCommit =
      Merkle.root (inH G) (saltedMats (alg.quotient (starkRun G pk alg salts claims).ch.beta
        (starkRun G pk alg salts claims).ch.gamma (starkRun G pk alg salts claims).ch.alpha)
        salts.quotient) := rfl

/-- The opened values and the accumulators are those of the algebraic part at the prover's
challenges. -/
theorem opened_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).stage1Opened =
        (alg.opened (starkRun G pk alg salts claims).ch).stage1 ∧
      (hidingSingleProofOf G pk alg salts claims fuel).stage2Opened =
        (alg.opened (starkRun G pk alg salts claims).ch).stage2 ∧
      (hidingSingleProofOf G pk alg salts claims fuel).quotientOpened =
        (alg.opened (starkRun G pk alg salts claims).ch).quotient ∧
      (hidingSingleProofOf G pk alg salts claims fuel).preprocessedOpened =
        (alg.opened (starkRun G pk alg salts claims).ch).preprocessed ∧
      (hidingSingleProofOf G pk alg salts claims fuel).intermediateAccumulators =
        alg.accs (starkRun G pk alg salts claims).ch.beta
          (starkRun G pk alg salts claims).ch.gamma :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The input openings: for every committed batch, its rows at the shifted query indices and the
honest hiding multi-proof of its salted tree. -/
theorem inputOpenings_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).openingProof.inputOpenings =
      ((inputBatches pk alg salts (starkRun G pk alg salts claims).ch).map
        (inputOpening G pk.pub.sys.fri (claimShape (honestClaims G pk alg salts claims))
          (honestFri G pk alg salts claims fuel).indices)).toArray := rfl

/-- The folding commitments are the roots of the salted trees of the round matrices. -/
theorem commitPhaseCommits_honest :
    (hidingSingleProofOf G pk alg salts claims fuel).openingProof.commitPhaseCommits =
      (honestFri G pk alg salts claims fuel).rounds.commits := rfl

end Commitments

/-! ## The folding rounds -/

section Rounds

variable (G : DomainSep.KeyedInput → Digest) (alg : HidingAlg) (salts : HidingSalts)
  (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState)

theorem size_friRun_commits (i : ℕ) :
    (friRun G alg salts ch sched bits fuel s i).commits.size = i :=
  (HonestProver.push_seq (A := fun i => (friRun G alg salts ch sched bits fuel s i).commits) rfl
    fun _ => ⟨_, rfl⟩).1 i

theorem size_friRun_witnesses (i : ℕ) :
    (friRun G alg salts ch sched bits fuel s i).witnesses.size = i :=
  (HonestProver.push_seq (A := fun i => (friRun G alg salts ch sched bits fuel s i).witnesses) rfl
    fun _ => ⟨_, rfl⟩).1 i

/-- The commitment of round `i`, among those held after a later round. -/
theorem getElem?_friRun_commits {i j : ℕ} (hij : i < j) :
    (friRun G alg salts ch sched bits fuel s j).commits[i]? =
      some (Merkle.root (friH G) (saltedMats
        [alg.friRound ch sched (friRun G alg salts ch sched bits fuel s i).betas i]
        (salts.fri i))) := by
  rw [(HonestProver.push_seq (A := fun i => (friRun G alg salts ch sched bits fuel s i).commits)
    rfl fun _ => ⟨_, rfl⟩).2 (i + 1) j hij i (Nat.lt_succ_self i)]
  change (Array.push _ _)[i]? = _
  rw [Array.getElem?_push, size_friRun_commits]; simp

/-- The witness of round `i`, among those held after a later round. -/
theorem getElem?_friRun_witnesses {i j : ℕ} (hij : i < j) :
    (friRun G alg salts ch sched bits fuel s j).witnesses[i]? =
      some (grindOf G fuel ((chalS G).observe (friRun G alg salts ch sched bits fuel s i).state
        (.digest (Merkle.root (friH G) (saltedMats
          [alg.friRound ch sched (friRun G alg salts ch sched bits fuel s i).betas i]
          (salts.fri i))))) bits) := by
  rw [(HonestProver.push_seq (A := fun i => (friRun G alg salts ch sched bits fuel s i).witnesses)
    rfl fun _ => ⟨_, rfl⟩).2 (i + 1) j hij i (Nat.lt_succ_self i)]
  change (Array.push _ _)[i]? = _
  rw [Array.getElem?_push, size_friRun_witnesses]; simp

/-- **The verifier's commit phase follows the prover's folding rounds.** -/
theorem commitPhase_friRun (j : ℕ) :
    ∀ i ≤ j, commitPhase (chalS G) bits (friRun G alg salts ch sched bits fuel s j).commits
        (friRun G alg salts ch sched bits fuel s j).witnesses i s =
      ((friRun G alg salts ch sched bits fuel s i).betas,
        (friRun G alg salts ch sched bits fuel s i).powOk,
        (friRun G alg salts ch sched bits fuel s i).state)
  | 0, _ => rfl
  | i + 1, hi => by
    rw [commitPhase, commitPhase_friRun j i (Nat.le_of_succ_le hi),
      Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      getElem?_friRun_commits G alg salts ch sched bits fuel s hi,
      getElem?_friRun_witnesses G alg salts ch sched bits fuel s hi]
    rfl

end Rounds

/-! ## The verifier derives the prover's challenges -/

section Transcript

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- The first message the verifier absorbs is the prover's. -/
theorem firstMessage_honest :
    firstMessage pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel) claims =
      firstMsg pk.pub (starkRun G pk alg salts claims).stage1Commit claims := rfl

/-- The verifier's lookup challenges on the honest proof are the prover's `β`, `γ`. -/
theorem lookupChallenges_honest :
    lookupChallenges (chalS G) ((chalS G).observeAll (v6ZkSingleInit pk.pub.key)
        (firstMessage pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel) claims)) =
      ((starkRun G pk alg salts claims).ch.beta, (starkRun G pk alg salts claims).ch.gamma,
        (starkRun G pk alg salts claims).lookupState) := by
  rw [firstMessage_honest]
  rfl

/-- The verifier's `α`, `ζ` on the honest proof are the prover's, and so is the state where the
opening proof starts. -/
theorem mainChallenges_honest :
    mainChallenges (chalS G) (starkRun G pk alg salts claims).lookupState
        (hidingSingleProofOf G pk alg salts claims fuel) =
      { alpha := (starkRun G pk alg salts claims).ch.alpha
        zeta := (starkRun G pk alg salts claims).ch.zeta
        state := (starkRun G pk alg salts claims).state } := rfl

/-- The verifier's opening claims on the honest proof are the prover's. -/
theorem openingClaimsZk_honest :
    openingClaimsZk pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel)
        (starkRun G pk alg salts claims).ch.zeta =
      honestClaims G pk alg salts claims := rfl

/-- **The verifier's FRI transcript on the honest opening proof** gives the prover's tensor
schedule, folding challenges, proof-of-work verdict and query indices. -/
theorem transcriptFromTensorMulti_honest :
    transcriptFromTensorMulti (InputProof := (zkInputMmcsOf .v6ZkSingle G).MultiProof)
        (CommitProof := (zkFriMmcsOf .v6ZkSingle G).MultiProof)
        (chalS G) (starkRun G pk alg salts claims).state pk.pub.sys.fri
        (claimShape (honestClaims G pk alg salts claims)) (honestArities G pk alg salts claims)
        (claimValues (honestClaims G pk alg salts claims))
        (hidingSingleProofOf G pk alg salts claims fuel).openingProof =
      { schedule := (honestFri G pk alg salts claims fuel).sched
        betas := (honestFri G pk alg salts claims fuel).rounds.betas
        powOk := (honestFri G pk alg salts claims fuel).rounds.powOk &&
          (honestFri G pk alg salts claims fuel).queryPowOk
        indices := (honestFri G pk alg salts claims fuel).indices } := by
  have h := commitPhase_friRun G alg salts (starkRun G pk alg salts claims).ch
    (honestFri G pk alg salts claims fuel).sched pk.pub.sys.fri.commitPowBits fuel
    (honestSchedState G pk alg salts claims) (honestArities G pk alg salts claims).length
    (honestArities G pk alg salts claims).length le_rfl
  let fr := honestFri G pk alg salts claims fuel
  let params := pk.pub.sys.fri
  let sq : ChallengerState → ChallengerState := fun s => (chalS G).observeAll s
    (finalMessageMulti (honestArities G pk alg salts claims) fr.finalPoly)
  exact congrArg (fun c : Array Ext × Bool × ChallengerState =>
    ({ schedule := fr.sched
       betas := c.1
       powOk := c.2.1 && ((chalS G).checkWitness (sq c.2.2) params.queryPowBits
         fr.queryWitness).1
       indices := ((chalS G).sampleIndices
         (logMaxHeight params.logBlowup (claimShape (honestClaims G pk alg salts claims)))
         params.numQueries
         ((chalS G).checkWitness (sq c.2.2) params.queryPowBits fr.queryWitness).2).toArray } :
      TensorChallenges Ext)) h

end Transcript

/-! ## The input openings are accepted -/

section Inputs

variable (G : DomainSep.KeyedInput → Digest)

/-- **The input openings of the honest prover are accepted**, by the salted scheme of the
single-proof verifier against `G`, for committed batches `bs` whose commitments are the roots of
their salted trees and whose dimensions are those the claims give, at query positions inside
every batch. -/
theorem inputChecks_honest (hP : PrunedComplete) (params : FriParams) (shape : ClaimShape)
    (bs : List (List (Matrix Goldilocks) × SaltTape)) (indices : Array ℕ)
    (hlen : shape.length = bs.length)
    (hdims : ∀ b (hb : b < bs.length),
      batchDims params.logBlowup (shape.getD b []) = dimsOf bs[b].1)
    (hne : ∀ b ∈ bs, b.1 ≠ [])
    (hwidth : ∀ b ∈ bs, ∀ M ∈ b.1, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width)
    (hidx : ∀ b ∈ bs, ∀ i ∈ inputIdx params shape indices b.1,
      i < 2 ^ Merkle.maxLogHeight (dimsOf b.1).toList) :
    inputChecks (zkInputMmcsOf .v6ZkSingle G) params shape
      (bs.map fun b => Merkle.root (inH G) (saltedMats b.1 b.2)).toArray
      (bs.map (inputOpening G params shape indices)).toArray indices = true := by
  unfold inputChecks
  rw [List.all_eq_true]
  intro b hb
  rw [List.mem_range, hlen] at hb
  have hc : (bs.map fun b => Merkle.root (inH G) (saltedMats b.1 b.2)).toArray[b]? =
      some (Merkle.root (inH G) (saltedMats bs[b].1 bs[b].2)) := by simp [hb]
  have ho : (bs.map (inputOpening G params shape indices)).toArray[b]? =
      some (inputOpening G params shape indices bs[b]) := by simp [hb]
  erw [hc, ho]
  dsimp only
  rw [hdims b hb]
  have hmem : bs[b] ∈ bs := List.getElem_mem hb
  exact hidingMmcs_verifyMultiBatch_salted hP (inH G) (hne _ hmem) (hwidth _ hmem) bs[b].2
    (inputIdx params shape indices bs[b].1) (hidx _ hmem)

end Inputs

/-! ## The verifier's verdict at the prover's challenges -/

section Verdict

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- **The single-proof verifier on the honest proof** (multi-arity profile) is the conjunction of
its checks at the challenges the prover sampled: shape, residual, claims accumulator, `ζ`, the
tensor cap, the opening proof from the prover's state after `ζ`, and the constraints at
`β`, `γ`, `α`, `ζ`. -/
theorem verifyTensorMultiArityZk_honest (hp : HidingParams) :
    verifyTensorMultiArityZk hp (zkInputMmcsOf .v6ZkSingle G) (zkFriMmcsOf .v6ZkSingle G)
        (zkChallengerOf .v6ZkSingle G) (v6ZkSingleInit pk.pub.key) pk.pub.sys claims
        (hidingSingleProofOf G pk alg salts claims fuel) =
      (shapeOkZk hp pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel)
        && residual (hidingSingleProofOf G pk alg salts claims fuel) == 0
        && ((claimsAccumulator (starkRun G pk alg salts claims).ch.beta
              (starkRun G pk alg salts claims).ch.gamma claims).1
          && (zetaOkZk pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel)
                (starkRun G pk alg salts claims).ch.zeta
            && tensorCapOk pk.pub.sys.fri (claimShape (honestClaims G pk alg salts claims))
            && verifyClaimsFromTensorMultiArity (zkInputMmcsOf .v6ZkSingle G)
                (zkFriMmcsOf .v6ZkSingle G) (chalS G) (starkRun G pk alg salts claims).state
                pk.pub.sys.fri (honestClaims G pk alg salts claims)
                (hidingSingleProofOf G pk alg salts claims fuel).openingProof
            && constraintsOkZk pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel)
                (starkRun G pk alg salts claims).ch.beta (starkRun G pk alg salts claims).ch.gamma
                (claimsAccumulator (starkRun G pk alg salts claims).ch.beta
                  (starkRun G pk alg salts claims).ch.gamma claims).2
                (starkRun G pk alg salts claims).ch.alpha
                (starkRun G pk alg salts claims).ch.zeta))) := by
  unfold verifyTensorMultiArityZk
  rfl

end Verdict

/-! ## Named obligations -/

section Obligations

/-- The algebraic part of a hiding single proof: the opened values, the published accumulators,
the opened rows of every input batch, the sibling values of every folding round, the final
polynomial. -/
structure AlgPart where
  opened : Opened
  accs : Array Ext
  inputRows : Array (Array (Array (Array Goldilocks)))
  siblings : Array (Array (Array Ext))
  finalPoly : Array Ext

/-- The algebraic part of a proof. -/
def algPartOf (p : Wire.ZkShardProof) : AlgPart where
  opened := ⟨p.quotientOpened, p.preprocessedOpened, p.stage1Opened, p.stage2Opened⟩
  accs := p.intermediateAccumulators
  inputRows := p.openingProof.inputOpenings.map (·.openedValues)
  siblings := p.openingProof.commitPhaseOpenings.map (·.siblingValues)
  finalPoly := p.openingProof.finalPoly

/-- The challenges of an honest run, as the verifier derives them: `β`, `γ`, `α`, `ζ`, the
tensor schedule, the folding challenges and the query indices. -/
structure RunChal where
  stark : StarkChal
  sched : TensorSchedule Ext
  betas : Array Ext
  indices : Array ℕ

/-- The challenges of the honest run against `G`. -/
def runChalOf (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) : RunChal where
  stark := (starkRun G pk alg salts claims).ch
  sched := (honestFri G pk alg salts claims fuel).sched
  betas := (honestFri G pk alg salts claims fuel).rounds.betas
  indices := (honestFri G pk alg salts claims fuel).indices

open Zk.HidingHeights Polynomial in
/-- **The algebraic part of the honest proof is a public image of the honest view.** For the
model `C` of the batch (`HidingHeights.HCircuit`), a reading `dec` of the challenges of a run
in the model (`ζ`, the query points of every layer, the batching weights), a FRI view map `V`
(the multi-arity folding view, `friMap`), the witness `t`, the accumulators `A₀` and the
algebraic randomness `r` (column blindings, slice masks, boundary mask, randomizer): for every
oracle and every salt tape, the algebraic part of the honest proof is `pub` applied to the
challenges and to `realView C (dec c) (V (dec c)) t A₀ r`. The map `pub` reads no witness and no
randomness; it only lays the view out as the proof stores it (rows at the query positions,
values at `ζ` and `g ζ`, accumulators `A₀ + μ`, sibling values of `multiRollView`, final
polynomial). -/
def AlgRealizes {F K : Type} [Field F] [Field K] [Algebra F K] {d n w S P R WR : ℕ}
    {β : Type} (C : HCircuit F K d n w S P R) (dec : RunChal → HChal C WR)
    (V : (ch : HChal C WR) → K[X] → (Fin R → K[X]) → β)
    (pub : (c : RunChal) → HView (dec c) β → AlgPart)
    (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)
    (t : Fin n → Fin w → F[X]) (A₀ : Fin P → K) (r : Rand C WR) : Prop :=
  ∀ (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    algPartOf (hidingSingleProofOf G pk alg salts claims fuel) =
      pub (runChalOf G pk alg salts claims fuel)
        (realView C (dec (runChalOf G pk alg salts claims fuel))
          (V (dec (runChalOf G pk alg salts claims fuel))) t A₀ r)

/-- **Completeness of the honest single prover**: the single check of the profile, against `G`,
accepts the honest proof. -/
def HidingSingleComplete (Pf : Profile) (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
    (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ) : Prop :=
  Pf.singleCheckZkOf G pk.pub.key pk.pub.sys claims
    (hidingSingleProofOf G pk alg salts claims fuel) = true

/-- The checks of the STARK part at the prover's challenges: shape, residual, claims
accumulator, `ζ`, tensor cap and constraints. They hold for an honest witness outside a set of
bad challenges (`ζ` on a trace domain, a zero lookup denominator). -/
def StarkChecksHonest (hp : HidingParams) (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
    (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ) : Prop :=
  let p := hidingSingleProofOf G pk alg salts claims fuel
  let ch := (starkRun G pk alg salts claims).ch
  let acc := claimsAccumulator ch.beta ch.gamma claims
  shapeOkZk hp pk.pub.sys p = true ∧ residual p = 0 ∧ acc.1 = true ∧
    zetaOkZk pk.pub.sys p ch.zeta = true ∧
    tensorCapOk pk.pub.sys.fri (claimShape (honestClaims G pk alg salts claims)) = true ∧
    constraintsOkZk pk.pub.sys p ch.beta ch.gamma acc.2 ch.alpha ch.zeta = true

/-- The checks of the FRI verifier at the prover's challenges other than the input
commitments: the claims are uniform, the proof has the multi-arity shape, the proof-of-work
checks passed, there are `numQueries` indices of the first domain, every query check passes
(widths, distinct points, the fold chain ending on the final polynomial) and the folding rows the
chain reconstructs are accepted under the round commitments. For an honest witness the fold
chain reconstructs the rows of the round matrices, and these hold by the folding identity of the
codewords (`mrLayer`). -/
def FriQueriesHonest (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) : Prop :=
  let p := hidingSingleProofOf G pk alg salts claims fuel
  let cl := honestClaims G pk alg salts claims
  let params := pk.pub.sys.fri
  let shape := claimShape cl
  let arities := honestArities G pk alg salts claims
  let fr := honestFri G pk alg salts claims fuel
  let ch : TensorChallenges Ext :=
    { schedule := fr.sched, betas := fr.rounds.betas, powOk := fr.rounds.powOk && fr.queryPowOk,
      indices := fr.indices }
  let n := logMaxHeight params.logBlowup shape
  let levelArr := Array.ofFn (n := arities.length + 1) fun r =>
    levelOpenings params.logBlowup shape n (cumLogArity arities r.val)
  let results := Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) params shape arities (fun r => levelArr.getD r [])
      (claimPoints cl) (claimValues cl) p.openingProof ch t.val (ch.indices.getD t.val 0)
  widthsUniform cl = true ∧
    shapeOkMultiArity (F := Goldilocks) arities params shape (cl.map (·.commitment))
      (claimPoints cl) (claimValues cl) p.openingProof = true ∧
    ch.powOk = true ∧ ch.indices.size = params.numQueries ∧
    (∀ t < params.numQueries, ch.indices.getD t 0 < 2 ^ n) ∧
    results.all (·.ok) = true ∧
    commitChecksMulti (zkFriMmcsOf .v6ZkSingle G) params.numQueries n arities
      p.openingProof.commitPhaseCommits p.openingProof.commitPhaseOpenings ch.indices
      (results.map (·.rows)) = true

end Obligations

/-! ## Completeness from the obligations -/

section Complete

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- The commitments of the honest opening claims are the roots of the salted trees of the
committed batches. For stage 1, stage 2 and the quotient this holds by definition
(`stage1Commit_honest`, `stage2Commit_honest`, `quotientCommit_honest`); for the fixed traces it
says that the key's fixed commitment is the salted root of `pk.fixed` with `pk.fixedSalt`. -/
def ClaimsCommitmentsHonest (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
    (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) : Prop :=
  (honestClaims G pk alg salts claims).map (·.commitment) =
    ((inputBatches pk alg salts (starkRun G pk alg salts claims).ch).map
      fun b => Merkle.root (inH G) (saltedMats b.1 b.2)).toArray


/-- **Completeness of the honest single prover from its obligations**: a multi-arity hiding
profile whose size checks pass accepts the honest proof against `G`, if the checks of the STARK
part and of the FRI queries hold at the prover's challenges, the pruned scheme is complete, the
claims commit to the salted roots of the batches, and the committed batches have the dimensions the
claims give, nonempty, with rows of their widths, opened inside. -/
theorem hidingSingleComplete_of (Pf : Profile) (hmulti : Pf.multiArity = true)
    (hsize : Pf.singleChecksZk pk.pub.sys claims
      (hidingSingleProofOf G pk alg salts claims fuel) = true)
    (hstark : StarkChecksHonest pk.pub.key.hidingParams G pk alg salts claims fuel)
    (hfri : FriQueriesHonest G pk alg salts claims fuel) (hP : PrunedComplete)
    (hcommit : ClaimsCommitmentsHonest G pk alg salts claims)
    (hlen : (claimShape (honestClaims G pk alg salts claims)).length =
      (inputBatches pk alg salts (starkRun G pk alg salts claims).ch).length)
    (hdims : ∀ b (hb : b < (inputBatches pk alg salts (starkRun G pk alg salts claims).ch).length),
      batchDims pk.pub.sys.fri.logBlowup
          ((claimShape (honestClaims G pk alg salts claims)).getD b []) =
        dimsOf (inputBatches pk alg salts (starkRun G pk alg salts claims).ch)[b].1)
    (hne : ∀ b ∈ inputBatches pk alg salts (starkRun G pk alg salts claims).ch, b.1 ≠ [])
    (hwidth : ∀ b ∈ inputBatches pk alg salts (starkRun G pk alg salts claims).ch, ∀ M ∈ b.1,
      ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width)
    (hidx : ∀ b ∈ inputBatches pk alg salts (starkRun G pk alg salts claims).ch,
      ∀ i ∈ inputIdx pk.pub.sys.fri (claimShape (honestClaims G pk alg salts claims))
        (honestFri G pk alg salts claims fuel).indices b.1,
      i < 2 ^ Merkle.maxLogHeight (dimsOf b.1).toList) :
    HidingSingleComplete Pf G pk alg salts claims fuel := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstark
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfri
  have hin := inputChecks_honest G hP pk.pub.sys.fri
    (claimShape (honestClaims G pk alg salts claims))
    (inputBatches pk alg salts (starkRun G pk alg salts claims).ch)
    (honestFri G pk alg salts claims fuel).indices hlen hdims hne hwidth hidx
  unfold ClaimsCommitmentsHonest at hcommit
  rw [← hcommit] at hin
  have f5' : (List.range pk.pub.sys.fri.numQueries).all (fun t =>
      decide ((honestFri G pk alg salts claims fuel).indices.getD t 0 <
        2 ^ logMaxHeight pk.pub.sys.fri.logBlowup
          (claimShape (honestClaims G pk alg salts claims)))) = true :=
    List.all_eq_true.mpr fun t ht => decide_eq_true (f5 t (List.mem_range.mp ht))
  unfold HidingSingleComplete Profile.singleCheckZkOf Profile.verifySingleZkOf
  rw [hsize, Bool.true_and]
  simp only [hmulti, ↓reduceIte]
  rw [verifyTensorMultiArityZk_honest]
  unfold verifyClaimsFromTensorMultiArity verifyFromTensorMultiArity verifyFromTensorWithSchedule
  rw [transcriptFromTensorMulti_honest]
  unfold verifyWithTensorMulti
  have h2' : (Stark.residual (hidingSingleProofOf G pk alg salts claims fuel) == 0) = true := by
    simp only [h2, beq_self_eq_true]
  have f4' : ((honestFri G pk alg salts claims fuel).indices.size ==
      pk.pub.sys.fri.numQueries) = true := beq_iff_eq.mpr f4
  have f3' : ((honestFri G pk alg salts claims fuel).rounds.powOk &&
      (honestFri G pk alg salts claims fuel).queryPowOk) = true := f3
  simp only [Bool.and_eq_true] at f3'
  obtain ⟨f3a, f3b⟩ := f3'
  simp only [Bool.and_eq_true]
  and_intros
  exacts [h1, h2', h3, h4, h5, f1, f2, f3a, f3b, f4', f5', hin, f6, f7, h6]

end Complete

end Cryptix.CertiFRI.Zk.HidingProver
