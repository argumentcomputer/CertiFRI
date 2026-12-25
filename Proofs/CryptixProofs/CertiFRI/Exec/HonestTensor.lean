import Cryptix.CertiFRI.Pcs
import CryptixProofs.CertiFRI.Exec.HonestTensor.ChecksMulti

/-!
# Completeness of the tensor-batched FRI verifiers, with the prover

The tensor-batched FRI verifiers that start from a caller's challenger state
accept the proof of the honest prover of `Exec/HonestTensor/Prover.lean`, for
binary folding and for folding by `2 ^ a` per round, over any two commitment
schemes whose honest openings verify (`HonestMmcs`).

* `completeness_honestProverTensor_from_of_pow`,
  `completeness_honestProverTensor_from`: `Fri.verifyFromTensor` accepts the
  honest commitments (`honestCommitmentsH`) and the honest proof
  (`honestProofTensor`).
* `completeness_honestProverTensorWithSchedule_from_of_pow`,
  `completeness_honestProverTensorWithSchedule_from`:
  `Fri.verifyFromTensorWithSchedule` accepts the honest proof under any valid
  schedule of arities (`honestProofTensorWithSchedule`).
* `completeness_honestProverTensorMulti_from_of_pow`,
  `completeness_honestProverTensorMulti_from`: `Fri.verifyFromTensorMultiArity`
  accepts the honest proof on the canonical schedule `scheduleOfShape`
  (`honestProofTensorMulti`). The schedule is valid for every statement of the
  required shape (`Fri.scheduleValid_scheduleOfShape`); no extra hypothesis.
* `completeness_verifyClaimsFromTensor`,
  `completeness_verifyClaimsFromTensorMultiArity`: the same for the verifiers
  on nested claims, when the commitments of the claims are the honest ones.
* `honestChallengesTensor_powOk_of_grind`,
  `honestChallengesTensor_powOk_of_bits_eq_zero` and their counterparts
  `honestChallengesM_powOk_of_grind`, `honestChallengesM_powOk_of_bits_eq_zero`:
  the prover's witnesses pass when the search succeeds in every state, and on
  any valid challenger when there is no proof of work. `checkWitness_of_bits_eq_zero`:
  with no proof of work and a challenger whose states are all valid, every
  search returns passing witnesses at the difficulties of the parameters.

The prover is a mathematical function, not a program: nothing here certifies a
prover implementation.

## What is assumed

* `FieldModel` and `WellFormed`, as everywhere in `Exec/`, and that every
  element of `K` has one representation in the executable extension field
  (`Function.Injective m.ext.toModel`): the verifier hashes the elements it
  computes, the prover commits to the elements `rep` picks.
* `HonestStatement`: behind the commitments are polynomials of the allowed
  degree, the rows of `w` are their evaluations, the claimed values are their
  values at the opening points, and no opening point lies on the coset of its
  matrix.
* `StatementShape`: the parameters, the shape and the numbers of opening
  points and claimed values are ones the shape checks accept.
* `hbatch`: every batch of the shape has a matrix; `hwidth`: every committed
  row of `w` has the width of its matrix. `HonestMmcs.accepts` needs both.
* `hbits`: the challenger samples integers below `2 ^ bits`.
* For the `_of_pow` variants: every witness of the prover's own run passed its
  check (`… .powOk = true`); otherwise `hgrind`: the search returns a passing
  witness in every state and for every difficulty.

The challenger and the commitment schemes are otherwise arbitrary, and no
random oracle is involved. The tensor schedule is arbitrary too: completeness
uses no property of the tensor weights.

## Not covered

Zero-knowledge; a prover program; what the caller's state `s` binds (the
commitments and the opening points are not absorbed by these verifiers).
-/

namespace Cryptix.CertiFRI.Exec

open Fri Polynomial HonestTensor

/-! ## The checks of the verifiers, from their conjuncts -/

namespace HonestTensor

section Assembly

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {params : FriParams} {shape : ClaimShape}
  {commitments : Array D} {points values : Array EF}
  {proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {ch : TensorChallenges EF}

/-- `Fri.verifyWithTensor` from its conjuncts. -/
theorem verifyWithTensor_of (hpow : ch.powOk = true)
    (hsize : ch.indices.size = params.numQueries)
    (hlt : ∀ t < params.numQueries,
      ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)
    (hin : inputChecks inputMmcs params shape commitments proof.inputOpenings ch.indices = true)
    (hok : ∀ t : Fin params.numQueries,
      (queryResultTensor (F := F) params shape points values proof ch t.val).ok = true)
    (hcommit : commitChecks friMmcs params.numQueries (logMaxHeight params.logBlowup shape)
      (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun t : Fin params.numQueries =>
        queryResultTensor (F := F) params shape points values proof ch t.val).map (·.rows)) =
        true) :
    verifyWithTensor inputMmcs friMmcs params shape commitments points values proof ch = true := by
  show (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun t =>
        decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks inputMmcs params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun t : Fin params.numQueries =>
        queryResultTensor (F := F) params shape points values proof ch t.val).all (·.ok)
      && commitChecks friMmcs params.numQueries
        (logMaxHeight params.logBlowup shape) (numRounds params shape) proof.commitPhaseCommits
        proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun t : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch t.val).map (·.rows)))
      = true
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hpow, hsize⟩, hlt⟩, hin⟩, ?_⟩, hcommit⟩
  rw [Array.all_eq_true]
  intro t ht
  rw [Array.size_ofFn] at ht
  simpa using hok ⟨t, ht⟩

/-- `Fri.verifyWithTensorMulti` from its conjuncts. -/
theorem verifyWithTensorMulti_of {arities : List ℕ} (hpow : ch.powOk = true)
    (hsize : ch.indices.size = params.numQueries)
    (hlt : ∀ t < params.numQueries,
      ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)
    (hin : inputChecks inputMmcs params shape commitments proof.inputOpenings ch.indices = true)
    (hok : ∀ t : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities points values proof ch t.val).ok =
        true)
    (hcommit : commitChecksMulti friMmcs params.numQueries (logMaxHeight params.logBlowup shape)
      arities proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun t : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities points values proof ch t.val).map
          (·.rows)) = true) :
    verifyWithTensorMulti inputMmcs friMmcs params shape arities commitments points values proof
      ch = true := by
  show (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun t =>
        decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks inputMmcs params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun t : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities points values proof ch t.val).all
          (·.ok)
      && commitChecksMulti friMmcs params.numQueries
        (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
        proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun t : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch
            t.val).map (·.rows)))
      = true
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hpow, hsize⟩, hlt⟩, hin⟩, ?_⟩, hcommit⟩
  rw [Array.all_eq_true]
  intro t ht
  rw [Array.size_ofFn] at ht
  simpa using hok ⟨t, ht⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The multi-arity commitment checks pass when every round has a commitment
and an opening for which the scheme accepts the rows of the queries. -/
theorem commitChecksMulti_of_open {numQueries n : ℕ} {arities : List ℕ} {commits : Array D}
    {openings : Array (CommitPhaseStep EF friMmcs.MultiProof)} {indices : Array ℕ}
    {rows : Array (List (Array EF))}
    (hopen : ∀ i < arities.length, ∃ (root : D) (opening : CommitPhaseStep EF friMmcs.MultiProof),
      commits[i]? = some root ∧ openings[i]? = some opening ∧
      friMmcs.verifyMultiBatch root
        #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
        (Array.ofFn (n := numQueries) fun t =>
          indices.getD t.val 0 >>> cumLogArity arities (i + 1))
        (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
        opening.openingProof = true) :
    commitChecksMulti friMmcs numQueries n arities commits openings indices rows = true := by
  simp only [commitChecksMulti, List.all_eq_true, List.mem_range]
  intro i hi
  obtain ⟨root, opening, hroot, ho, hv⟩ := hopen i hi
  rw [hroot, ho]
  exact hv

end Assembly

end HonestTensor

/-! ## Binary folding -/

section Binary

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (wf : WellFormed m params shape) {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (s : σ)
  (w : Committed F K) (points values : Array EF) (grind : σ → ℕ → F)

/-- **The witnesses of the binary prover pass when the search succeeds** in
every state and for every difficulty. -/
theorem honestChallengesTensor_powOk_of_grind
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    (honestChallengesTensor m params shape wf friH chal s w points values grind).powOk = true := by
  change ((commitRunT m params shape wf friH chal s w points values grind).powOk &&
    (chal.checkWitness _ params.queryPowBits (grind _ params.queryPowBits)).1) = true
  rw [hgrind, Bool.and_true]
  exact powOk_run params chal grind _ (fun s => hgrind s _) _ _

/-- **Without proof of work, the witnesses of the binary prover pass** on any
valid challenger, whatever the search returns. -/
theorem honestChallengesTensor_powOk_of_bits_eq_zero (hcommit : params.commitPowBits = 0)
    (hquery : params.queryPowBits = 0) (hok : ∀ s, chal.ok s = true) :
    (honestChallengesTensor m params shape wf friH chal s w points values grind).powOk = true := by
  change ((commitRunT m params shape wf friH chal s w points values grind).powOk &&
    (chal.checkWitness _ params.queryPowBits (grind _ params.queryPowBits)).1) = true
  rw [hquery, HonestProver.checkWitness_zero chal _ _ (hok _), Bool.and_true]
  exact powOk_run params chal grind _
    (fun s => by rw [hcommit]; exact HonestProver.checkWitness_zero chal s _ (hok s)) _ _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- With no proof of work and a challenger whose states are all valid, every
witness of every search passes at the difficulties the parameters ask for. -/
theorem checkWitness_of_bits_eq_zero (hcommit : params.commitPowBits = 0)
    (hquery : params.queryPowBits = 0) (hok : ∀ s, chal.ok s = true) :
    ∀ s, ∀ bits ∈ [params.commitPowBits, params.queryPowBits],
      (chal.checkWitness s bits (grind s bits)).1 = true := by
  intro s bits hbits
  have h0 : bits = 0 := by
    rcases List.mem_pair.mp hbits with h | h <;> omega
  rw [h0]
  exact HonestProver.checkWitness_zero chal s _ (hok s)

/-- The query indices of the prover are indices of the first domain, when the
challenger samples integers in range. -/
theorem honestChallengesTensor_indices_lt
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits) (t : ℕ) :
    (honestChallengesTensor m params shape wf friH chal s w points values grind).indices.getD
        t 0 < 2 ^ logMaxHeight params.logBlowup shape :=
  HonestProver.getD_lt
    (fun x hx => HonestProver.sampleIndices_lt hbits _ _ _ x (List.mem_toArray.mp hx)) t

/-- **Completeness of `Fri.verifyFromTensor`, with the prover.** For an honest
statement of the required shape, `Fri.verifyFromTensor`, started from the
caller's state `s`, accepts the honest commitments and the honest proof,
provided every witness of the prover's own run passed its check. -/
theorem completeness_honestProverTensor_from_of_pow [Inhabited D]
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hshape : StatementShape F params shape points values)
    (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hpow : (honestChallengesTensor m params shape wf friH chal s w points values grind).powOk =
      true) :
    Fri.verifyFromTensor inputMmcs friMmcs chal s params shape
      (honestCommitmentsH params shape inH w) points values
      (honestProofTensor m params shape wf inH friH chal s w points values grind) = true := by
  unfold verifyFromTensor
  rw [transcriptFromTensor_honestProofTensor]
  set ch := honestChallengesTensor m params shape wf friH chal s w points values grind with hch
  set proof := honestProofTensor m params shape wf inH friH chal s w points values grind
    with hproof
  have hidx : ∀ t, ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape :=
    honestChallengesTensor_indices_lt m params shape wf friH chal s w points values grind hbits
  have hin : proof.inputOpenings = Array.ofFn (n := shape.length) fun b =>
      inputOpeningH inH params shape w ch.indices b.val := rfl
  have hrows : ∀ t < params.numQueries, ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow (queryRows proof t) o.batch o.matrix =
        w.row o.batch o.matrix
          (ch.indices.getD t 0 >>> (logMaxHeight params.logBlowup shape - o.logHeight)) :=
    fun t ht o ho => openedRow_inputOpeningH hin ht ho
  have hsize : ∀ t < params.numQueries, ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t) o.batch o.matrix).size = o.width := fun t ht o ho => by
    rw [hrows t ht o ho]
    exact size_row_of_mem_openingRefs hwidth (hidx t) ho
  have hsib : ∀ t < params.numQueries, ∀ r < numRounds params shape,
      m.ext.toModel (sibling proof r t) =
        (wordT m params shape wf w points values ch.schedule ch.betas r).eval
          (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
            ((modelParams m params shape wf).n - r) ((ch.indices.getD t 0 >>> r) ^^^ 1)) := by
    intro t ht r hr
    have h : sibling proof r t =
        rep m ((wordT m params shape wf w points values ch.schedule ch.betas r).eval
          (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
            (logMaxHeight params.logBlowup shape - r) ((ch.indices.getD t 0 >>> r) ^^^ 1))) := by
      simp [hproof, sibling, honestProofTensor, roundOpeningT, hr, ht]; rfl
    rw [h, toModel_rep]
    rfl
  have hfinal : polyOfCoeffs (proof.finalPoly.toList.map m.ext.toModel) =
      wordT m params shape wf w points values ch.schedule ch.betas (numRounds params shape) := by
    refine HonestProver.polyOfCoeffs_rep m ?_
    have h := honestPoly_degree_lt (Q := tensorPoly m params shape wf w points values ch.schedule)
      (fun r => m.ext.toModel (ch.betas.getD r 0)) (R := numRounds params shape)
      (L := params.finalPolyLen) (fun j _ => degree_tensorPoly_lt hst ch.schedule j)
      (numRounds params shape) le_rfl
    rwa [Nat.sub_self, pow_zero, one_mul] at h
  have hok : ∀ t : Fin params.numQueries,
      (queryResultTensor (F := F) params shape points values proof ch t.val).ok = true :=
    fun t => checkQueryTensor_ok hst (hidx t.val) (hrows t.val t.isLt) (hsize t.val t.isLt)
      (hsib t.val t.isLt) hfinal
  have hshapeOk : shapeOk (F := F) params shape (honestCommitmentsH params shape inH w) points
      values proof = true := by
    refine HonestProver.shapeOk_of_sizes hshape Array.size_ofFn
      (size_commits _ _ _ _ _ _) (size_witnesses _ _ _ _ _ _) Array.size_ofFn
      (fun o ho => ?_) Array.size_ofFn Array.size_ofFn (fun b hb => ?_)
    · obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp ho
      refine ⟨rfl, Array.size_ofFn, fun v hv => ?_⟩
      obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hv
      rfl
    · refine ⟨inputOpeningH inH params shape w ch.indices b,
        by simp [hproof, honestProofTensor, hb]; rfl, by simp [inputOpeningH, inputIndices],
        fun v hv => ?_⟩
      obtain ⟨x, -, rfl⟩ := Array.mem_map.mp hv
      rw [Merkle.size_rowsAt, HonestProver.length_inputMatrices]
  refine Bool.and_eq_true_iff.mpr ⟨hshapeOk, verifyWithTensor_of hpow ?_ (fun t _ => hidx t)
    (inputChecks_honest inH hbatch hwidth hidx) hok ?_⟩
  · simp only [hch, honestChallengesTensor, List.size_toArray,
      CompletenessChecks.length_sampleIndices]
  · refine CompletenessChecks.commitChecks_of_open friMmcs fun i hi => ?_
    have hword : wordT m params shape wf w points values ch.schedule
        (run params chal grind
          (roundCommitT m params shape wf friH w points values
            (scheduleOf shape params chal s values).1)
          (scheduleOf shape params chal s values).2 i).betas i =
        wordT m params shape wf w points values ch.schedule ch.betas i :=
      wordT_congr m params shape wf w points values _ fun r hr =>
        (getElem?_betas params chal grind _ _ hi.le hr).symm
    set M := HonestProver.roundMatrix m params shape wf
      (wordT m params shape wf w points values ch.schedule ch.betas i) i
    refine ⟨friH.commit [M], roundOpeningT m params shape wf friH w points values ch i, ?_,
      by simp [hproof, honestProofTensor, hi]; rfl, ?_⟩
    · change (commitRunT m params shape wf friH chal s w points values grind).commits[i]? = _
      rw [commitRunT, getElem?_commits params chal grind _ _ hi]
      exact congrArg some (congrArg (fun G => friH.commit
        [HonestProver.roundMatrix m params shape wf G i]) hword)
    · have hrowt : ∀ t : Fin params.numQueries,
          (queryResultTensor (F := F) params shape points values proof ch t.val).rows.getD i
            (0, 0) =
          (rep m ((wordT m params shape wf w points values ch.schedule ch.betas i).eval
              (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
                (logMaxHeight params.logBlowup shape - i)
                (2 * (ch.indices.getD t.val 0 >>> (i + 1))))),
            rep m ((wordT m params shape wf w points values ch.schedule ch.betas i).eval
              (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
                (logMaxHeight params.logBlowup shape - i)
                (2 * (ch.indices.getD t.val 0 >>> (i + 1)) + 1)))) := fun t =>
        rows_checkQueryTensor hinj hst (hidx t.val) (hrows t.val t.isLt) (hsize t.val t.isLt)
          (hsib t.val t.isLt) hi
      have h := friH.accepts [M] (List.cons_ne_nil _ _)
        (fun M' hM' _ _ => by rw [List.mem_singleton.mp hM']; rfl)
        (Array.ofFn (n := params.numQueries) fun t => ch.indices.getD t.val 0 >>> (i + 1))
        (by
          intro x hx
          obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
          rw [Merkle.maxLogHeight_dimsOf_singleton]
          have hlt := HonestProver.shiftRight_sub_lt (hidx t.val)
            (Nat.sub_le (logMaxHeight params.logBlowup shape) (i + 1))
          have hsub : logMaxHeight params.logBlowup shape -
              (logMaxHeight params.logBlowup shape - (i + 1)) = i + 1 := by
            have : i < logMaxHeight params.logBlowup shape :=
              lt_of_lt_of_le hi (Nat.sub_le _ _)
            omega
          rw [hsub] at hlt
          exact hlt)
      rw [Array.map_ofFn] at h
      simp only [Function.comp_def, Merkle.rowsAt_singleton] at h
      simp only [Checks.getD_map_ofFn, hrowt]
      exact h

/-- **Completeness of `Fri.verifyFromTensor`, with a prover whose witness
search succeeds.** -/
theorem completeness_honestProverTensor_from [Inhabited D]
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hshape : StatementShape F params shape points values)
    (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    Fri.verifyFromTensor inputMmcs friMmcs chal s params shape
      (honestCommitmentsH params shape inH w) points values
      (honestProofTensor m params shape wf inH friH chal s w points values grind) = true :=
  completeness_honestProverTensor_from_of_pow m params shape wf inH friH chal s w points values
    grind hinj hst hshape hbatch hwidth hbits
    (honestChallengesTensor_powOk_of_grind m params shape wf friH chal s w points values grind
      hgrind)

end Binary

/-! ## Folding by `2 ^ a` -/

section Multi

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (arities : List ℕ) (wf : WellFormed m params shape) {inputMmcs : Mmcs F D}
  {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs)
  (chal : Challenger σ F EF D) (s : σ) (w : Committed F K) (points values : Array EF)
  (grind : σ → ℕ → F)

/-- **The witnesses of the prover under a schedule pass when the search
succeeds** in every state and for every difficulty. -/
theorem honestChallengesM_powOk_of_grind
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    (honestChallengesM m params shape arities wf friH chal s w points values grind).powOk =
      true := by
  change ((commitRunM m params shape arities wf friH chal s w points values grind).powOk &&
    (chal.checkWitness _ params.queryPowBits (grind _ params.queryPowBits)).1) = true
  rw [hgrind, Bool.and_true]
  exact powOk_run params chal grind _ (fun s => hgrind s _) _ _

/-- **Without proof of work, the witnesses of the prover under a schedule
pass** on any valid challenger, whatever the search returns. -/
theorem honestChallengesM_powOk_of_bits_eq_zero (hcommit : params.commitPowBits = 0)
    (hquery : params.queryPowBits = 0) (hok : ∀ s, chal.ok s = true) :
    (honestChallengesM m params shape arities wf friH chal s w points values grind).powOk =
      true := by
  change ((commitRunM m params shape arities wf friH chal s w points values grind).powOk &&
    (chal.checkWitness _ params.queryPowBits (grind _ params.queryPowBits)).1) = true
  rw [hquery, HonestProver.checkWitness_zero chal _ _ (hok _), Bool.and_true]
  exact powOk_run params chal grind _
    (fun s => by rw [hcommit]; exact HonestProver.checkWitness_zero chal s _ (hok s)) _ _

/-- The query indices of the prover under a schedule are indices of the first
domain, when the challenger samples integers in range. -/
theorem honestChallengesM_indices_lt
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits) (t : ℕ) :
    (honestChallengesM m params shape arities wf friH chal s w points values grind).indices.getD
        t 0 < 2 ^ logMaxHeight params.logBlowup shape :=
  HonestProver.getD_lt
    (fun x hx => HonestProver.sampleIndices_lt hbits _ _ _ x (List.mem_toArray.mp hx)) t

/-- **Completeness of `Fri.verifyFromTensorWithSchedule`, with the prover.**
For an honest statement of the required shape and any schedule `arities` that
`Fri.scheduleValid` accepts, the verifier, started from the caller's state `s`,
accepts the honest commitments and the honest proof folding by `2 ^ a` in a
round of arity `a`, provided every witness of the prover's own run passed its
check. -/
theorem completeness_honestProverTensorWithSchedule_from_of_pow [Inhabited D]
    (hvalid : scheduleValid params shape arities = true)
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hshape : StatementShape F params shape points values)
    (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hpow : (honestChallengesM m params shape arities wf friH chal s w points values
      grind).powOk = true) :
    Fri.verifyFromTensorWithSchedule inputMmcs friMmcs chal s params shape arities
      (honestCommitmentsH params shape inH w) points values
      (honestProofTensorWithSchedule m params shape arities wf inH friH chal s w points values
        grind) = true := by
  unfold verifyFromTensorWithSchedule
  rw [transcriptFromTensorMulti_honestProofTensorWithSchedule]
  obtain ⟨-, hsumeq, -⟩ := scheduleValid_iff.mp hvalid
  have hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
  have hR : numRounds params shape = arities.sum := by
    unfold numRounds
    omega
  set ch := honestChallengesM m params shape arities wf friH chal s w points values grind
    with hch
  set proof := honestProofTensorWithSchedule m params shape arities wf inH friH chal s w points
    values grind with hproof
  have hidx : ∀ t, ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape :=
    honestChallengesM_indices_lt m params shape arities wf friH chal s w points values grind hbits
  have hin : proof.inputOpenings = Array.ofFn (n := shape.length) fun b =>
      inputOpeningH inH params shape w ch.indices b.val := rfl
  have hrows : ∀ t < params.numQueries, ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow (queryRows proof t) o.batch o.matrix =
        w.row o.batch o.matrix
          (ch.indices.getD t 0 >>> (logMaxHeight params.logBlowup shape - o.logHeight)) :=
    fun t ht o ho => openedRow_inputOpeningH hin ht ho
  have hsize : ∀ t < params.numQueries, ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t) o.batch o.matrix).size = o.width := fun t ht o ho => by
    rw [hrows t ht o ho]
    exact size_row_of_mem_openingRefs hwidth (hidx t) ho
  have hsibs : ∀ t < params.numQueries, ∀ k < arities.length, siblingsMulti proof k t =
      siblingsM m params shape arities wf
        (wordM m params shape arities wf w points values ch.schedule ch.betas k) k
        (ch.indices.getD t 0) := by
    intro t ht k hk
    simp [hproof, siblingsMulti, honestProofTensorWithSchedule, roundOpeningM, hk, ht]; rfl
  have hfinal : polyOfCoeffs (proof.finalPoly.toList.map m.ext.toModel) =
      wordM m params shape arities wf w points values ch.schedule ch.betas arities.length := by
    refine HonestProver.polyOfCoeffs_rep m ?_
    have h := degree_honestPolyMulti_lt (arities := arities)
      (Q := fun r => tensorPoly m params shape wf w points values ch.schedule
        (cumLogArity arities r))
      (fun r => m.ext.toModel (ch.betas.getD r 0)) (L := params.finalPolyLen)
      (fun r _ => by
        have h := degree_tensorPoly_lt hst ch.schedule (cumLogArity arities r)
        rwa [hR] at h)
      arities.length le_rfl
    rwa [cumLogArity_length, Nat.sub_self, pow_zero, one_mul] at h
  have hok : ∀ t : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities points values proof ch t.val).ok =
        true :=
    fun t => checkQueryTensorMulti_ok hinj hst hsumeq (hidx t.val) (hrows t.val t.isLt)
      (hsize t.val t.isLt) (hsibs t.val t.isLt) hfinal
  have hshapeOk : shapeOkMultiArity (F := F) arities params shape
      (honestCommitmentsH params shape inH w) points values proof = true := by
    simp only [shapeOkMultiArity, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape.numQueries_ne, hshape.maxLogArity_ne⟩, hshape.flatten_ne⟩,
      fun ms hms => ⟨hshape.numPoints_ne ms hms, hshape.finalHeight_le ms hms⟩⟩,
      hshape.le_twoAdicity⟩, hvalid⟩, Array.size_ofFn⟩, hshape.size_points⟩,
      hshape.size_values⟩, size_commits _ _ _ _ _ _⟩, size_witnesses _ _ _ _ _ _⟩,
      Array.size_ofFn⟩, fun i hi => ?_⟩, Array.size_ofFn⟩, Array.size_ofFn⟩, fun b hb => ?_⟩
    · have hop : proof.commitPhaseOpenings[i]? =
          some (roundOpeningM m params shape arities wf friH w points values ch i) := by
        simp [hproof, honestProofTensorWithSchedule, hi]; rfl
      rw [hop]
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
      refine ⟨⟨rfl, Array.size_ofFn⟩, fun v hv => ?_⟩
      obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hv
      exact Array.size_ofFn
    · have hop : proof.inputOpenings[b]? =
          some (inputOpeningH inH params shape w ch.indices b) := by
        simp [hproof, honestProofTensorWithSchedule, hb]; rfl
      rw [hop]
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
      refine ⟨by simp [inputOpeningH, inputIndices], fun v hv => ?_⟩
      obtain ⟨x, -, rfl⟩ := Array.mem_map.mp hv
      rw [Merkle.size_rowsAt, HonestProver.length_inputMatrices]
  refine Bool.and_eq_true_iff.mpr ⟨hshapeOk, verifyWithTensorMulti_of hpow ?_ (fun t _ => hidx t)
    (inputChecks_honest inH hbatch hwidth hidx) hok ?_⟩
  · simp only [hch, honestChallengesM, List.size_toArray,
      CompletenessChecks.length_sampleIndices]
  · refine commitChecksMulti_of_open fun i hi => ?_
    have hword : wordM m params shape arities wf w points values ch.schedule
        (run params chal grind
          (roundCommitM m params shape arities wf friH w points values
            (scheduleOf shape params chal s values).1)
          (scheduleOf shape params chal s values).2 i).betas i =
        wordM m params shape arities wf w points values ch.schedule ch.betas i :=
      wordM_congr m params shape arities wf w points values _ fun r hr =>
        (getElem?_betas params chal grind _ _ hi.le hr).symm
    set M := roundMatrixMulti m params shape arities wf
      (wordM m params shape arities wf w points values ch.schedule ch.betas i) i
    refine ⟨friH.commit [M], roundOpeningM m params shape arities wf friH w points values ch i,
      ?_, by simp [hproof, honestProofTensorWithSchedule, hi]; rfl, ?_⟩
    · change (commitRunM m params shape arities wf friH chal s w points values grind).commits[i]?
        = _
      rw [commitRunM, getElem?_commits params chal grind _ _ hi]
      exact congrArg some (congrArg (fun G => friH.commit
        [roundMatrixMulti m params shape arities wf G i]) hword)
    · have hrowt : ∀ t : Fin params.numQueries,
          (queryResultTensorMulti (F := F) params shape arities points values proof ch
            t.val).rows.getD i #[] =
          M.row (ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1)) := fun t =>
        rows_checkQueryTensorMulti hinj hst hsum (hidx t.val) (hrows t.val t.isLt)
          (hsize t.val t.isLt) (hsibs t.val t.isLt) hi
      have hcum : cumLogArity arities (i + 1) ≤ logMaxHeight params.logBlowup shape :=
        (cumLogArity_le_sum arities (i + 1)).trans hsum
      have h := friH.accepts [M] (List.cons_ne_nil _ _)
        (fun M' hM' _ _ => by rw [List.mem_singleton.mp hM']; simp [M, roundMatrixMulti])
        (Array.ofFn (n := params.numQueries) fun t =>
          ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1))
        (by
          intro x hx
          obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
          rw [Merkle.maxLogHeight_dimsOf_singleton]
          have hlt := HonestProver.shiftRight_sub_lt (hidx t.val)
            (Nat.sub_le (logMaxHeight params.logBlowup shape) (cumLogArity arities (i + 1)))
          have hsub : logMaxHeight params.logBlowup shape -
              (logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1)) =
              cumLogArity arities (i + 1) := by omega
          rw [hsub] at hlt
          exact hlt)
      rw [Array.map_ofFn] at h
      simp only [Function.comp_def, Merkle.rowsAt_singleton] at h
      simp only [Checks.getD_map_ofFn, hrowt]
      exact h

/-- **Completeness of `Fri.verifyFromTensorWithSchedule`, with a prover whose
witness search succeeds.** -/
theorem completeness_honestProverTensorWithSchedule_from [Inhabited D]
    (hvalid : scheduleValid params shape arities = true)
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hshape : StatementShape F params shape points values)
    (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    Fri.verifyFromTensorWithSchedule inputMmcs friMmcs chal s params shape arities
      (honestCommitmentsH params shape inH w) points values
      (honestProofTensorWithSchedule m params shape arities wf inH friH chal s w points values
        grind) = true :=
  completeness_honestProverTensorWithSchedule_from_of_pow m params shape arities wf inH friH chal
    s w points values grind hvalid hinj hst hshape hbatch hwidth hbits
    (honestChallengesM_powOk_of_grind m params shape arities wf friH chal s w points values grind
      hgrind)

end Multi

section MultiCanonical

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (m : FieldModel F EF K) (params : FriParams) (shape : ClaimShape)
  (wf : WellFormed m params shape) {inputMmcs : Mmcs F D}
  {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs)
  (chal : Challenger σ F EF D) (s : σ) (w : Committed F K) (points values : Array EF)
  (grind : σ → ℕ → F)

/-- **The challenges of the honest multi-arity prover** on the canonical
schedule `scheduleOfShape params shape`. -/
noncomputable def honestChallengesTensorMulti : TensorChallenges EF :=
  honestChallengesM m params shape (scheduleOfShape params shape) wf friH chal s w points values
    grind

/-- **Completeness of `Fri.verifyFromTensorMultiArity`, with the prover.** For
an honest statement of the required shape, the multi-arity verifier on the
canonical schedule, started from the caller's state `s`, accepts the honest
commitments and the honest proof, provided every witness of the prover's own
run passed its check. The canonical schedule is valid for every such
statement, so nothing is assumed about it. -/
theorem completeness_honestProverTensorMulti_from_of_pow [Inhabited D]
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hshape : StatementShape F params shape points values)
    (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hpow : (honestChallengesTensorMulti m params shape wf friH chal s w points values
      grind).powOk = true) :
    Fri.verifyFromTensorMultiArity inputMmcs friMmcs chal s params shape
      (honestCommitmentsH params shape inH w) points values
      (honestProofTensorMulti m params shape wf inH friH chal s w points values grind) = true :=
  completeness_honestProverTensorWithSchedule_from_of_pow m params shape
    (scheduleOfShape params shape) wf inH friH chal s w points values grind
    (scheduleValid_scheduleOfShape (Nat.pos_of_ne_zero hshape.maxLogArity_ne) hshape.flatten_ne
      hshape.finalHeight_le)
    hinj hst hshape hbatch hwidth hbits hpow

/-- **Completeness of `Fri.verifyFromTensorMultiArity`, with a prover whose
witness search succeeds.** -/
theorem completeness_honestProverTensorMulti_from [Inhabited D]
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hshape : StatementShape F params shape points values)
    (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    Fri.verifyFromTensorMultiArity inputMmcs friMmcs chal s params shape
      (honestCommitmentsH params shape inH w) points values
      (honestProofTensorMulti m params shape wf inH friH chal s w points values grind) = true :=
  completeness_honestProverTensorMulti_from_of_pow m params shape wf inH friH chal s w points
    values grind hinj hst hshape hbatch hwidth hbits
    (honestChallengesM_powOk_of_grind m params shape _ wf friH chal s w points values grind
      hgrind)

end MultiCanonical

/-! ## The verifiers on nested claims -/

section Claims

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [Inhabited D] (m : FieldModel F EF K) (params : FriParams)
  (claims : Array (CommitmentOpening EF D)) (wf : WellFormed m params (claimShape claims))
  {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs)
  (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (s : σ) (w : Committed F K)
  (grind : σ → ℕ → F)

/-- **Completeness of `Fri.verifyClaimsFromTensor`, with the prover.** For
nested claims whose values are uniform in width and whose commitments are the
honest commitments to `w`, and whose flattened statement is honest and of the
required shape, the verifier accepts the honest proof of the flattened
statement. -/
theorem completeness_verifyClaimsFromTensor (hunif : widthsUniform claims = true)
    (hcomm : claims.map (·.commitment) = honestCommitmentsH params (claimShape claims) inH w)
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params (claimShape claims) wf w (claimPoints claims)
      (claimValues claims))
    (hshape : StatementShape F params (claimShape claims) (claimPoints claims)
      (claimValues claims))
    (hbatch : ∀ mats ∈ claimShape claims, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      (claimShape claims)[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    Fri.verifyClaimsFromTensor inputMmcs friMmcs chal s params claims
      (honestProofTensor m params (claimShape claims) wf inH friH chal s w (claimPoints claims)
        (claimValues claims) grind) = true := by
  unfold verifyClaimsFromTensor
  rw [hunif, hcomm, Bool.true_and]
  exact completeness_honestProverTensor_from m params _ wf inH friH chal s w _ _ grind hinj hst
    hshape hbatch hwidth hbits hgrind

/-- **Completeness of `Fri.verifyClaimsFromTensorMultiArity`, with the
prover.** The multi-arity counterpart of `completeness_verifyClaimsFromTensor`,
on the canonical schedule. -/
theorem completeness_verifyClaimsFromTensorMultiArity (hunif : widthsUniform claims = true)
    (hcomm : claims.map (·.commitment) = honestCommitmentsH params (claimShape claims) inH w)
    (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params (claimShape claims) wf w (claimPoints claims)
      (claimValues claims))
    (hshape : StatementShape F params (claimShape claims) (claimPoints claims)
      (claimValues claims))
    (hbatch : ∀ mats ∈ claimShape claims, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      (claimShape claims)[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    Fri.verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s params claims
      (honestProofTensorMulti m params (claimShape claims) wf inH friH chal s w
        (claimPoints claims) (claimValues claims) grind) = true := by
  unfold verifyClaimsFromTensorMultiArity
  rw [hunif, hcomm, Bool.true_and]
  exact completeness_honestProverTensorMulti_from m params _ wf inH friH chal s w _ _ grind hinj
    hst hshape hbatch hwidth hbits hgrind

end Claims

end Cryptix.CertiFRI.Exec
