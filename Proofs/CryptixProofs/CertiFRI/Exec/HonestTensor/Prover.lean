import CryptixProofs.CertiFRI.Exec.HonestTensor.Poly
import CryptixProofs.CertiFRI.Exec.HonestMmcs

/-!
# Completeness under tensor batching: the honest prover

An honest prover for the tensor-batched FRI verifiers that start from a caller
state (`Fri.verifyFromTensor`, binary folding; `Fri.verifyFromTensorWithSchedule`
and `Fri.verifyFromTensorMultiArity`, folding by `2 ^ a` per round), over any
two commitment schemes with an honest prover (`HonestMmcs`).

Nothing here is a program: the prover picks representations of field elements
with `rep`, and the commitments and openings of the commitment schemes are
mathematical functions of the committed matrices. No prover program is
certified.

## The prover

From the committed data `w`, the opening points, the claimed values, the
challenger in the caller's state `s`, and a witness search `grind`:

1. `honestCommitmentsH`: for each batch, the commitment to its matrices
   (`HonestProver.inputMatrices`). These belong to the caller's protocol: the
   verifier does not absorb them.
2. `scheduleOf`: absorb the claimed values and sample the tensor schedule.
3. `HonestTensor.run`: the folding rounds. In round `i` the prover commits to
   the polynomial of the round for the challenges it holds, absorbs the
   commitment, searches a witness, checks it and squeezes the folding
   challenge. Binary folding commits to `HonestProver.roundMatrix` of
   `wordT` (width two); folding by `2 ^ a` commits to `roundMatrixMulti` of
   `wordM` (width `2 ^ a`, row `p` holding the values at the indices
   `p * 2 ^ a + r` of the level).
4. The final polynomial: the coefficients of the polynomial after the last
   round. Then it absorbs the final message (`finalMessage`, or
   `finalMessageMulti` with the arity of every round), searches the last
   witness, checks it and squeezes the query indices.
5. The openings: every input batch and the matrix of every round at the query
   indices, with the rows of the matrices and the proofs of the commitment
   schemes. The sibling values of a round of arity `2 ^ a` are the values of
   the row other than the one at the query's position, in ascending order.

## What is proved

* `HonestTensor.commitPhase_run`: the verifier's commit phase, on the
  commitments and witnesses of the prover, goes through the prover's states.
* `transcriptFromTensor_honestProofTensor`,
  `transcriptFromTensorMulti_honestProofTensorWithSchedule`: the challenges
  the verifier derives from the honest proof are those the prover used.

The theorems hold for every challenger, every pair of commitment schemes with
an honest prover and every witness search.
-/

namespace Cryptix.CertiFRI.Exec

open Fri Polynomial

namespace HonestTensor

/-! ## Folding rounds, for any commitments -/

section Run

variable {σ F EF D : Type} (params : FriParams) (chal : Challenger σ F EF D)
  (grind : σ → ℕ → F) (commitOf : Array EF → ℕ → D)

/-- Round `i` of the prover: commit with `commitOf` for the folding challenges
held so far, absorb the commitment, search a witness, check it, squeeze the
folding challenge. -/
def step (i : ℕ) (r : HonestProver.Run σ F EF D) : HonestProver.Run σ F EF D :=
  let commit := commitOf r.betas i
  let s := chal.observe r.state (.digest commit)
  let witness := grind s params.commitPowBits
  let pow := chal.checkWitness s params.commitPowBits witness
  let beta := chal.sampleExt pow.2
  { state := beta.2
    commits := r.commits.push commit
    witnesses := r.witnesses.push witness
    betas := r.betas.push beta.1
    powOk := r.powOk && pow.1 }

/-- The prover after `i` folding rounds, started with the challenger in state `s`. -/
def run (s : σ) : ℕ → HonestProver.Run σ F EF D
  | 0 => { state := s, commits := #[], witnesses := #[], betas := #[], powOk := true }
  | i + 1 => step params chal grind commitOf i (run s i)

/-- After `i` rounds the prover holds `i` commitments. -/
theorem size_commits (s : σ) (i : ℕ) :
    (run params chal grind commitOf s i).commits.size = i :=
  (HonestProver.push_seq (A := fun i => (run params chal grind commitOf s i).commits) rfl
    fun _ => ⟨_, rfl⟩).1 i

/-- After `i` rounds the prover holds `i` witnesses. -/
theorem size_witnesses (s : σ) (i : ℕ) :
    (run params chal grind commitOf s i).witnesses.size = i :=
  (HonestProver.push_seq (A := fun i => (run params chal grind commitOf s i).witnesses) rfl
    fun _ => ⟨_, rfl⟩).1 i

/-- The folding challenges of the rounds before `i` do not change after round `i`. -/
theorem getElem?_betas (s : σ) {i j : ℕ} (hij : i ≤ j) {k : ℕ} (hk : k < i) :
    (run params chal grind commitOf s j).betas[k]? =
      (run params chal grind commitOf s i).betas[k]? :=
  (HonestProver.push_seq (A := fun i => (run params chal grind commitOf s i).betas) rfl
    fun _ => ⟨_, rfl⟩).2 i j hij k hk

/-- The commitment of round `i`, in the commitments the prover holds after a
later round. -/
theorem getElem?_commits (s : σ) {i j : ℕ} (hij : i < j) :
    (run params chal grind commitOf s j).commits[i]? =
      some (commitOf (run params chal grind commitOf s i).betas i) := by
  rw [(HonestProver.push_seq (A := fun i => (run params chal grind commitOf s i).commits) rfl
    fun _ => ⟨_, rfl⟩).2 (i + 1) j hij i (Nat.lt_succ_self i)]
  change (Array.push _ _)[i]? = _
  rw [Array.getElem?_push, size_commits, ite_eq_left rfl]

/-- The witness of round `i`, in the witnesses the prover holds after a later
round. -/
theorem getElem?_witnesses (s : σ) {i j : ℕ} (hij : i < j) :
    (run params chal grind commitOf s j).witnesses[i]? =
      some (grind (chal.observe (run params chal grind commitOf s i).state
        (.digest (commitOf (run params chal grind commitOf s i).betas i)))
        params.commitPowBits) := by
  rw [(HonestProver.push_seq (A := fun i => (run params chal grind commitOf s i).witnesses) rfl
    fun _ => ⟨_, rfl⟩).2 (i + 1) j hij i (Nat.lt_succ_self i)]
  change (Array.push _ _)[i]? = _
  rw [Array.getElem?_push, size_witnesses, ite_eq_left rfl]

/-- **The verifier's commit phase follows the prover.** -/
theorem commitPhase_run [FieldOps F] [Inhabited D] (s : σ) (j : ℕ) :
    ∀ i ≤ j, commitPhase chal params.commitPowBits (run params chal grind commitOf s j).commits
        (run params chal grind commitOf s j).witnesses i s =
      ((run params chal grind commitOf s i).betas, (run params chal grind commitOf s i).powOk,
        (run params chal grind commitOf s i).state)
  | 0, _ => rfl
  | i + 1, hi => by
    rw [commitPhase, commitPhase_run s j i (Nat.le_of_succ_le hi),
      Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      getElem?_commits params chal grind commitOf s hi,
      getElem?_witnesses params chal grind commitOf s hi]
    rfl

/-- If the search finds a passing witness for the difficulty of the folding
rounds in every state, every witness of the folding rounds passes. -/
theorem powOk_run
    (hgrind : ∀ s,
      (chal.checkWitness s params.commitPowBits (grind s params.commitPowBits)).1 = true)
    (s : σ) : ∀ i, (run params chal grind commitOf s i).powOk = true
  | 0 => rfl
  | i + 1 => by
    change ((run params chal grind commitOf s i).powOk &&
      (chal.checkWitness _ params.commitPowBits (grind _ params.commitPowBits)).1) = true
    rw [powOk_run hgrind s i, hgrind, Bool.and_self]

end Run

/-! ## Input openings -/

section Inputs

variable {F K D : Type} [Field K] {inputMmcs : Mmcs F D}

/-- The positions of the queries in the tree of batch `b`: the query indices
shifted to the tallest matrix of the batch. -/
def inputIndices (params : FriParams) (shape : ClaimShape) (indices : Array ℕ) (b : ℕ) :
    Array ℕ :=
  Array.ofFn (n := params.numQueries) fun t =>
    indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
      Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList)

/-- The opening of input batch `b` at the query indices: the rows of the
matrices of the batch, and the proof of the commitment scheme. -/
def inputOpeningH (inH : HonestMmcs inputMmcs) (params : FriParams) (shape : ClaimShape)
    (w : Committed F K) (indices : Array ℕ) (b : ℕ) : BatchOpening F inputMmcs.MultiProof where
  openedValues := (inputIndices params shape indices b).map
    (Merkle.rowsAt (HonestProver.inputMatrices params shape w b))
  openingProof := inH.prove (HonestProver.inputMatrices params shape w b)
    (inputIndices params shape indices b)

end Inputs

end HonestTensor

/-- **The commitments of the honest prover**: for each batch of the shape, the
commitment of the scheme to the matrices of the batch, whose rows are the rows
of the committed data `w`. -/
def honestCommitmentsH {F K D : Type} [Field K] {inputMmcs : Mmcs F D} (params : FriParams)
    (shape : ClaimShape) (inH : HonestMmcs inputMmcs) (w : Committed F K) : Array D :=
  Array.ofFn (n := shape.length) fun b =>
    inH.commit (HonestProver.inputMatrices params shape w b.val)

namespace HonestTensor

section Common

variable {σ F EF D : Type} [FieldOps EF]

/-- The tensor schedule of the prover, and the state after it: absorb the
claimed values, then sample the schedule as the verifier does. -/
def scheduleOf (shape : ClaimShape) (params : FriParams) (chal : Challenger σ F EF D) (s : σ)
    (values : Array EF) : TensorSchedule EF × σ :=
  TensorSchedule.sample chal (chal.observeAll s (values.toList.map .ext)) (maxWidth shape)
    (maxOpeningsPerHeight params.logBlowup shape)

end Common

/-! ## Binary folding -/

section Binary

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (wf : WellFormed m params shape) {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (s : σ)
  (w : Committed F K) (points values : Array EF) (grind : σ → ℕ → F)

/-- The polynomial of binary round `i`, for the schedule and the folding
challenges the prover holds. -/
noncomputable def wordT (sched : TensorSchedule EF) (betas : Array EF) (i : ℕ) : K[X] :=
  honestPoly (tensorPoly m params shape wf w points values sched)
    (fun r => m.ext.toModel (betas.getD r 0)) i

/-- The polynomial of round `i` is the same for two arrays of folding
challenges that agree before `i`. -/
theorem wordT_congr (sched : TensorSchedule EF) {betas betas' : Array EF} {i : ℕ}
    (h : ∀ r < i, betas[r]? = betas'[r]?) :
    wordT m params shape wf w points values sched betas i =
      wordT m params shape wf w points values sched betas' i := by
  unfold wordT
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [honestPoly]
    rw [ih fun r hr => h r (Nat.lt_succ_of_lt hr), Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, h i (Nat.lt_succ_self i)]

/-- The commitment of binary round `i`. -/
noncomputable def roundCommitT (sched : TensorSchedule EF) (betas : Array EF) (i : ℕ) : D :=
  friH.commit [HonestProver.roundMatrix m params shape wf
    (wordT m params shape wf w points values sched betas i) i]

/-- The prover after the last binary folding round. -/
noncomputable def commitRunT : HonestProver.Run σ F EF D :=
  run params chal grind
    (roundCommitT m params shape wf friH w points values (scheduleOf shape params chal s values).1)
    (scheduleOf shape params chal s values).2 (numRounds params shape)

/-- The final polynomial of the binary prover. -/
noncomputable def finalPolyT : Array EF :=
  Array.ofFn (n := params.finalPolyLen) fun k =>
    rep m ((wordT m params shape wf w points values (scheduleOf shape params chal s values).1
      (commitRunT m params shape wf friH chal s w points values grind).betas
      (numRounds params shape)).coeff k.val)

/-- The state after the final message of the binary prover. -/
noncomputable def queryStateT : σ :=
  chal.observeAll (commitRunT m params shape wf friH chal s w points values grind).state
    (finalMessage (numRounds params shape)
      (finalPolyT m params shape wf friH chal s w points values grind))

/-- The last witness of the binary prover. -/
noncomputable def queryWitnessT : F :=
  grind (queryStateT m params shape wf friH chal s w points values grind) params.queryPowBits

/-- The last proof-of-work check of the binary prover. -/
noncomputable def queryPowT : Bool × σ :=
  chal.checkWitness (queryStateT m params shape wf friH chal s w points values grind)
    params.queryPowBits (queryWitnessT m params shape wf friH chal s w points values grind)

end Binary

end HonestTensor

section BinaryProver

open HonestTensor

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (wf : WellFormed m params shape) {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (s : σ)
  (w : Committed F K) (points values : Array EF) (grind : σ → ℕ → F)

/-- **The challenges of the honest binary prover**: the tensor schedule and the
folding challenges it sampled, whether every witness of its search passed, and
the query indices. -/
noncomputable def honestChallengesTensor : TensorChallenges EF where
  schedule := (scheduleOf shape params chal s values).1
  betas := (commitRunT m params shape wf friH chal s w points values grind).betas
  powOk := (commitRunT m params shape wf friH chal s w points values grind).powOk &&
    (queryPowT m params shape wf friH chal s w points values grind).1
  indices := (chal.sampleIndices (logMaxHeight params.logBlowup shape) params.numQueries
    (queryPowT m params shape wf friH chal s w points values grind).2).toArray

namespace HonestTensor

/-- The opening of binary round `i` for the challenges `ch`: for each query, the
value of the polynomial of the round at the other point of the query's pair,
and the proof of the commitment scheme for the rows of the queries. -/
noncomputable def roundOpeningT (ch : TensorChallenges EF) (i : ℕ) :
    CommitPhaseStep EF friMmcs.MultiProof where
  logArity := 1
  siblingValues := Array.ofFn (n := params.numQueries) fun t =>
    #[rep m ((wordT m params shape wf w points values ch.schedule ch.betas i).eval
      (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
        (logMaxHeight params.logBlowup shape - i) ((ch.indices.getD t.val 0 >>> i) ^^^ 1)))]
  openingProof := friH.prove
    [HonestProver.roundMatrix m params shape wf
      (wordT m params shape wf w points values ch.schedule ch.betas i) i]
    (Array.ofFn (n := params.numQueries) fun t => ch.indices.getD t.val 0 >>> (i + 1))

end HonestTensor

/-- **The proof of the honest binary tensor-batched prover.** -/
noncomputable def honestProofTensor :
    FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof where
  commitPhaseCommits := (commitRunT m params shape wf friH chal s w points values grind).commits
  commitPowWitnesses := (commitRunT m params shape wf friH chal s w points values grind).witnesses
  inputOpenings := Array.ofFn (n := shape.length) fun b =>
    inputOpeningH inH params shape w
      (honestChallengesTensor m params shape wf friH chal s w points values grind).indices b.val
  commitPhaseOpenings := Array.ofFn (n := numRounds params shape) fun i =>
    roundOpeningT m params shape wf friH w points values
      (honestChallengesTensor m params shape wf friH chal s w points values grind) i.val
  finalPoly := finalPolyT m params shape wf friH chal s w points values grind
  queryPowWitness := queryWitnessT m params shape wf friH chal s w points values grind

/-- **The verifier derives, from the honest binary proof, the challenges the
prover used.** -/
theorem transcriptFromTensor_honestProofTensor [Inhabited D] :
    transcriptFromTensor chal s params shape values
        (honestProofTensor m params shape wf inH friH chal s w points values grind) =
      honestChallengesTensor m params shape wf friH chal s w points values grind := by
  have h := commitPhase_run params chal grind
    (roundCommitT m params shape wf friH w points values (scheduleOf shape params chal s values).1)
    (scheduleOf shape params chal s values).2 (numRounds params shape)
    (numRounds params shape) le_rfl
  unfold transcriptFromTensor transcriptTailTensor
  simp only [honestProofTensor]
  unfold commitRunT
  rw [show TensorSchedule.sample chal (chal.observeAll s (values.toList.map .ext)) (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) = scheduleOf shape params chal s values
    from rfl, h]
  rfl

end BinaryProver

/-! ## Folding by `2 ^ a` -/

namespace HonestTensor

section Multi

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (arities : List ℕ) (wf : WellFormed m params shape) {inputMmcs : Mmcs F D}
  {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs)
  (chal : Challenger σ F EF D) (s : σ) (w : Committed F K) (points values : Array EF)
  (grind : σ → ℕ → F)

/-- The polynomial of round `i` under the schedule `arities`, for the schedule
and the folding challenges the prover holds. Round `r` takes in the opening
groups of level `cumLogArity arities r`. -/
noncomputable def wordM (sched : TensorSchedule EF) (betas : Array EF) (i : ℕ) : K[X] :=
  honestPolyMulti arities
    (fun r => tensorPoly m params shape wf w points values sched (cumLogArity arities r))
    (fun r => m.ext.toModel (betas.getD r 0)) i

/-- The polynomial of round `i` is the same for two arrays of folding
challenges that agree before `i`. -/
theorem wordM_congr (sched : TensorSchedule EF) {betas betas' : Array EF} {i : ℕ}
    (h : ∀ r < i, betas[r]? = betas'[r]?) :
    wordM m params shape arities wf w points values sched betas i =
      wordM m params shape arities wf w points values sched betas' i :=
  honestPolyMulti_congr arities _ fun r hr => by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, h r hr]

/-- The matrix of round `i` of arity `2 ^ a`, for the polynomial `G` of the
round: width `2 ^ a` and log-height `n - cumLogArity arities (i + 1)`. Row `p`
holds representations of the values of `G` at the points of the indices
`p * 2 ^ a + r` of level `cumLogArity arities i`. -/
noncomputable def roundMatrixMulti (G : K[X]) (i : ℕ) : Merkle.Matrix EF where
  logHeight := logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1)
  width := 2 ^ arities.getD i 1
  row p := Array.ofFn (n := 2 ^ arities.getD i 1) fun r =>
    rep m (G.eval (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
      (logMaxHeight params.logBlowup shape - cumLogArity arities i)
      (p * 2 ^ arities.getD i 1 + r.val)))

/-- The commitment of round `i` under the schedule `arities`. -/
noncomputable def roundCommitM (sched : TensorSchedule EF) (betas : Array EF) (i : ℕ) : D :=
  friH.commit [roundMatrixMulti m params shape arities wf
    (wordM m params shape arities wf w points values sched betas i) i]

/-- The prover after the last folding round under the schedule `arities`. -/
noncomputable def commitRunM : HonestProver.Run σ F EF D :=
  run params chal grind
    (roundCommitM m params shape arities wf friH w points values
      (scheduleOf shape params chal s values).1)
    (scheduleOf shape params chal s values).2 arities.length

/-- The final polynomial under the schedule `arities`. -/
noncomputable def finalPolyM : Array EF :=
  Array.ofFn (n := params.finalPolyLen) fun k =>
    rep m ((wordM m params shape arities wf w points values
      (scheduleOf shape params chal s values).1
      (commitRunM m params shape arities wf friH chal s w points values grind).betas
      arities.length).coeff k.val)

/-- The state after the final message under the schedule `arities`. -/
noncomputable def queryStateM : σ :=
  chal.observeAll (commitRunM m params shape arities wf friH chal s w points values grind).state
    (finalMessageMulti arities
      (finalPolyM m params shape arities wf friH chal s w points values grind))

/-- The last witness under the schedule `arities`. -/
noncomputable def queryWitnessM : F :=
  grind (queryStateM m params shape arities wf friH chal s w points values grind)
    params.queryPowBits

/-- The last proof-of-work check under the schedule `arities`. -/
noncomputable def queryPowM : Bool × σ :=
  chal.checkWitness (queryStateM m params shape arities wf friH chal s w points values grind)
    params.queryPowBits (queryWitnessM m params shape arities wf friH chal s w points values grind)

/-- The challenges of the honest prover under the schedule `arities`. -/
noncomputable def honestChallengesM : TensorChallenges EF where
  schedule := (scheduleOf shape params chal s values).1
  betas := (commitRunM m params shape arities wf friH chal s w points values grind).betas
  powOk := (commitRunM m params shape arities wf friH chal s w points values grind).powOk &&
    (queryPowM m params shape arities wf friH chal s w points values grind).1
  indices := (chal.sampleIndices (logMaxHeight params.logBlowup shape) params.numQueries
    (queryPowM m params shape arities wf friH chal s w points values grind).2).toArray

/-- The sibling values of a query at index `idx` in round `i`, for the
polynomial `G` of the round: the values of the row of the query other than the
one at its position `k = (idx >>> cum i) % 2 ^ a`, in ascending order. -/
noncomputable def siblingsM (G : K[X]) (i idx : ℕ) : Array EF :=
  Array.ofFn (n := 2 ^ arities.getD i 1 - 1) fun j =>
    rep m (G.eval (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
      (logMaxHeight params.logBlowup shape - cumLogArity arities i)
      ((idx >>> (cumLogArity arities i + arities.getD i 1)) * 2 ^ arities.getD i 1 +
        if j.val < (idx >>> cumLogArity arities i) % 2 ^ arities.getD i 1 then j.val
        else j.val + 1)))

/-- The opening of round `i` under the schedule `arities`, for the challenges `ch`. -/
noncomputable def roundOpeningM (ch : TensorChallenges EF) (i : ℕ) :
    CommitPhaseStep EF friMmcs.MultiProof where
  logArity := arities.getD i 1
  siblingValues := Array.ofFn (n := params.numQueries) fun t =>
    siblingsM m params shape arities wf
      (wordM m params shape arities wf w points values ch.schedule ch.betas i) i
      (ch.indices.getD t.val 0)
  openingProof := friH.prove
    [roundMatrixMulti m params shape arities wf
      (wordM m params shape arities wf w points values ch.schedule ch.betas i) i]
    (Array.ofFn (n := params.numQueries) fun t =>
      ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1))

end Multi

end HonestTensor

section MultiProver

open HonestTensor

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (arities : List ℕ) (wf : WellFormed m params shape) {inputMmcs : Mmcs F D}
  {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs)
  (chal : Challenger σ F EF D) (s : σ) (w : Committed F K) (points values : Array EF)
  (grind : σ → ℕ → F)

/-- **The proof of the honest tensor-batched prover under the schedule
`arities`**, folding by `2 ^ a` in a round of arity `a`. -/
noncomputable def honestProofTensorWithSchedule :
    FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof where
  commitPhaseCommits :=
    (commitRunM m params shape arities wf friH chal s w points values grind).commits
  commitPowWitnesses :=
    (commitRunM m params shape arities wf friH chal s w points values grind).witnesses
  inputOpenings := Array.ofFn (n := shape.length) fun b =>
    inputOpeningH inH params shape w
      (honestChallengesM m params shape arities wf friH chal s w points values grind).indices b.val
  commitPhaseOpenings := Array.ofFn (n := arities.length) fun i =>
    roundOpeningM m params shape arities wf friH w points values
      (honestChallengesM m params shape arities wf friH chal s w points values grind) i.val
  finalPoly := finalPolyM m params shape arities wf friH chal s w points values grind
  queryPowWitness := queryWitnessM m params shape arities wf friH chal s w points values grind

/-- **The proof of the honest multi-arity tensor-batched prover** on the
canonical schedule `scheduleOfShape params shape`. -/
noncomputable def honestProofTensorMulti :
    FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof :=
  honestProofTensorWithSchedule m params shape (scheduleOfShape params shape) wf inH friH chal s w
    points values grind

/-- **The verifier derives, from the honest proof under the schedule `arities`,
the challenges the prover used.** -/
theorem transcriptFromTensorMulti_honestProofTensorWithSchedule [Inhabited D] :
    transcriptFromTensorMulti chal s params shape arities values
        (honestProofTensorWithSchedule m params shape arities wf inH friH chal s w points values
          grind) =
      honestChallengesM m params shape arities wf friH chal s w points values grind := by
  have h := commitPhase_run params chal grind
    (roundCommitM m params shape arities wf friH w points values
      (scheduleOf shape params chal s values).1)
    (scheduleOf shape params chal s values).2 arities.length arities.length le_rfl
  unfold transcriptFromTensorMulti transcriptTailTensorMulti
  simp only [honestProofTensorWithSchedule]
  unfold commitRunM
  rw [show TensorSchedule.sample chal (chal.observeAll s (values.toList.map .ext)) (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) = scheduleOf shape params chal s values
    from rfl, h]
  rfl

end MultiProver

end Cryptix.CertiFRI.Exec
