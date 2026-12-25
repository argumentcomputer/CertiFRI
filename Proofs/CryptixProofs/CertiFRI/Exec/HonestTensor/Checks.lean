import CryptixProofs.CertiFRI.Exec.HonestTensor.Prover

/-!
# Completeness under tensor batching: the checks, one by one

What the tensor-batched verifiers compute on the proof of the honest prover of
`Exec/HonestTensor/Prover.lean`, check by check. The lemmas about one query
are stated for any proof whose opened rows, sibling values and final
polynomial have the stated values, and any challenges; the assembly is in
`Exec/HonestTensor.lean`.

* `HonestTensor.openedRow_inputOpeningH`, `HonestTensor.inputChecks_honest`:
  the opened rows are the committed rows, and the commitment checks of the
  input batches pass (`HonestMmcs.accepts`).
* `HonestTensor.toModel_foldChain_tensor`, `HonestTensor.checkQueryTensor_ok`,
  `HonestTensor.rows_checkQueryTensor`: binary folding. The fold chain walks
  `wordT`, every check of the query passes, and the rows the fold chain
  reconstructs are the committed rows.

## What is assumed

The statement is honest (`HonestStatement`); the query index is an index of the
first domain; the committed rows of `w` have the widths of their matrices; for
the rows of the fold chain, `m.ext.toModel` is injective (the verifier hashes
the elements it computes, the prover commits to the elements `rep` picks).
-/

namespace Cryptix.CertiFRI.Exec

open Fri Polynomial

namespace HonestTensor

/-! ## The input batches -/

section Inputs

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] {params : FriParams} {shape : ClaimShape} {inputMmcs : Mmcs F D}
  {inH : HonestMmcs inputMmcs} {w : Committed F K}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- **The opened rows are the committed ones.** In a proof whose input openings
are the honest ones for the query indices `indices`, the row a query opens of
the matrix of an opening group is the row of `w` at the index of the query,
shifted to the height of the matrix. -/
theorem openedRow_inputOpeningH {indices : Array ℕ} {CommitProof : Type}
    {proof : FriProof F EF D inputMmcs.MultiProof CommitProof}
    (hpf : proof.inputOpenings = Array.ofFn (n := shape.length) fun b =>
      inputOpeningH inH params shape w indices b.val)
    {t : ℕ} (ht : t < params.numQueries) {o : OpeningRef}
    (ho : o ∈ openingRefs params.logBlowup shape) :
    openedRow (queryRows proof t) o.batch o.matrix =
      w.row o.batch o.matrix
        (indices.getD t 0 >>> (logMaxHeight params.logBlowup shape - o.logHeight)) := by
  obtain ⟨mats, ms, hmats, hms, hh, -⟩ := exists_of_mem_openingRefs ho
  have hb : o.batch < shape.length := (List.getElem?_eq_some_iff.mp hmats).1
  have hrows : (queryRows proof t).getD o.batch #[] =
      Merkle.rowsAt (HonestProver.inputMatrices params shape w o.batch)
        (indices.getD t 0 >>> (logMaxHeight params.logBlowup shape -
          Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD o.batch [])).toList)) := by
    simp [queryRows, hpf, inputOpeningH, inputIndices, hb, ht]
  rw [openedRow, hrows, HonestProver.getD_rowsAt_inputMatrices hmats hms, hh]

omit [FieldOps F] [TwoAdicOps F] in
/-- The committed row of the matrix of an opening group, at an index of the
first domain shifted to the height of the matrix, has the width of the group. -/
theorem size_row_of_mem_openingRefs
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    {idx : ℕ} (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape) {o : OpeningRef}
    (ho : o ∈ openingRefs params.logBlowup shape) :
    (w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight))).size =
      o.width := by
  obtain ⟨mats, ms, hmats, hms, hh, hw⟩ := exists_of_mem_openingRefs ho
  rw [hw]
  refine hwidth _ _ mats ms hmats hms _ ?_
  rw [← hh]
  exact HonestProver.shiftRight_sub_lt hidx (logHeight_le_of_mem_openingRefs ho)

omit [FieldOps F] [TwoAdicOps F] in
variable (inH) in
/-- **The commitment checks of the input batches pass**, for the honest
commitments and openings at query indices of the first domain. -/
theorem inputChecks_honest (hbatch : ∀ mats ∈ shape, mats ≠ [])
    (hwidth : ∀ (b mi : ℕ) (mats : List MatrixShape) (ms : MatrixShape),
      shape[b]? = some mats → mats[mi]? = some ms →
        ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width)
    {indices : Array ℕ} (hidx : ∀ t, indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape) :
    inputChecks inputMmcs params shape (honestCommitmentsH params shape inH w)
      (Array.ofFn (n := shape.length) fun b => inputOpeningH inH params shape w indices b.val)
      indices = true := by
  refine CompletenessChecks.inputChecks_of_open inputMmcs fun b hb =>
    ⟨inH.commit (HonestProver.inputMatrices params shape w b),
      inputOpeningH inH params shape w indices b, by simp [honestCommitmentsH, hb],
      by simp [hb], ?_⟩
  have h := inH.accepts (HonestProver.inputMatrices params shape w b)
    (HonestProver.inputMatrices_ne_nil hbatch hb) (HonestProver.width_inputMatrices hwidth b)
    (inputIndices params shape indices b)
    (by
      intro x hx
      obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
      rw [HonestProver.dimsOf_inputMatrices]
      exact HonestProver.shiftRight_sub_lt (hidx t.val) (maxLogHeight_batchDims_le b))
  rw [HonestProver.dimsOf_inputMatrices] at h
  exact h

end Inputs

/-! ## Binary folding: one query -/

section BinaryQuery

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] {m : FieldModel F EF K} {params : FriParams} {shape : ClaimShape}
  {wf : WellFormed m params shape} {w : Committed F K} {points values : Array EF}
  {InputProof CommitProof : Type}

/-- The reduced openings of a query of the binary verifier, read in `K`, are the
values of the `tensorPoly`s at the query's points. -/
theorem toModel_reducedOpeningsTensor_honest
    (hst : HonestStatement m params shape wf w points values) (sched : TensorSchedule EF)
    {rows : Array (Array (Array F))} {idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow rows o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow rows o.batch o.matrix).size = o.width)
    {j : ℕ} (hj : j ≤ numRounds params shape) :
    m.ext.toModel ((reducedOpeningsTensor (F := F) (logMaxHeight params.logBlowup shape)
        (numRounds params shape) (levelOpeningsOf params shape) sched points values rows
        idx).getD j 0) =
      (tensorPoly m params shape wf w points values sched j).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - j) (idx >>> j)) := by
  have hlt : j < numRounds params shape + 1 := Nat.lt_succ_of_le hj
  rw [← toModel_reducedOpeningTensor_level hst sched hidx hrows hsize
    (hj.trans (Nat.sub_le _ _))]
  simp only [reducedOpeningsTensor, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt,
    ↓reduceDIte, Option.getD_some, levelOpeningsOf_eq params shape hj]

/-- **The binary fold chain walks the polynomials of the honest prover.** For a
query whose opened rows are the committed ones and whose sibling values are the
values of `wordT` at the other point of the pair, the fold chain after `i`
rounds is the value of `wordT … i` at the query's point of level `i`. -/
theorem toModel_foldChain_tensor (hst : HonestStatement m params shape wf w points values)
    (sched : TensorSchedule EF) (betas : Array EF) {rows : Array (Array (Array F))}
    {sib : ℕ → EF} {idx : ℕ} (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow rows o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow rows o.batch o.matrix).size = o.width)
    (hsib : ∀ r < numRounds params shape, m.ext.toModel (sib r) =
      (wordT m params shape wf w points values sched betas r).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - r) ((idx >>> r) ^^^ 1)))
    {i : ℕ} (hi : i ≤ numRounds params shape) :
    m.ext.toModel (Fri.foldChain (F := F) (logMaxHeight params.logBlowup shape)
        (reducedOpeningsTensor (F := F) (logMaxHeight params.logBlowup shape)
          (numRounds params shape) (levelOpeningsOf params shape) sched points values rows idx)
        sib betas idx i).1 =
      (wordT m params shape wf w points values sched betas i).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - i) (idx >>> i)) := by
  rw [Arith.toModel_foldChain m params shape wf _ sib betas _
    (fun r => m.ext.toModel (betas.getD r 0)) idx (Nat.sub_le _ _) (fun _ _ => rfl)
    (fun _ _ => rfl) hi]
  exact foldChain_eq_eval (modelParams m params shape wf) _ _ _ _ idx i
    (hi.trans (Nat.sub_le _ _))
    (fun j hj => toModel_reducedOpeningsTensor_honest hst sched hidx hrows hsize (hj.trans hi))
    (fun r hr => hsib r (lt_of_lt_of_le hr hi))

/-- **Every check of a binary query passes**: the widths of the opened rows,
that no opening point is a query point, the last reduced opening for a constant
final polynomial, and the comparison with the final polynomial. -/
theorem checkQueryTensor_ok (hst : HonestStatement m params shape wf w points values)
    {proof : FriProof F EF D InputProof CommitProof} {ch : TensorChallenges EF} {t idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow (queryRows proof t) o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t) o.batch o.matrix).size = o.width)
    (hsib : ∀ r < numRounds params shape, m.ext.toModel (sibling proof r t) =
      (wordT m params shape wf w points values ch.schedule ch.betas r).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - r) ((idx >>> r) ^^^ 1)))
    (hfinal : polyOfCoeffs (proof.finalPoly.toList.map m.ext.toModel) =
      wordT m params shape wf w points values ch.schedule ch.betas (numRounds params shape)) :
    (checkQueryTensor (F := F) params shape (levelOpeningsOf params shape) points values proof ch
      t idx).ok = true := by
  simp only [checkQueryTensor, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro o ho
    rw [beq_iff_eq]
    exact hsize o ho
  · rw [List.all_eq_true]
    rintro ⟨p, pointIdx⟩ hmem
    have hp : (pointRefs params.logBlowup shape)[pointIdx]? = some p :=
      List.mem_zipIdx_iff_getElem?.mp hmem
    simp only [CompletenessChecks.ne_cosetPoint m params shape wf hst hp, Bool.not_false]
  · rw [Bool.or_eq_true]
    by_cases h0 : params.logFinalPolyLen = 0
    · right
      rw [m.ext.beq_iff, toModel_reducedOpeningsTensor_honest hst ch.schedule hidx hrows hsize
        le_rfl, tensorPoly_eq_zero hst ch.schedule h0, eval_zero, m.ext.map_zero]
    · left
      simpa using h0
  · rw [m.ext.beq_iff, toModel_foldChain_tensor hst ch.schedule ch.betas hidx hrows hsize hsib
      le_rfl, m.ext.horner_eq_eval, m.embed,
      toModel_domainPoint m params shape wf (j := numRounds params shape) (Nat.sub_le _ _), hfinal]
    rfl

/-- **The rows of a binary query are the committed rows.** Under the hypotheses
of `checkQueryTensor_ok` and injectivity of `m.ext.toModel`, the row the fold
chain reconstructs in round `i` holds the representations of the values of
`wordT … i` at the points of the indices `2 * p` and `2 * p + 1`, for `p` the
row of the query. -/
theorem rows_checkQueryTensor (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    {proof : FriProof F EF D InputProof CommitProof} {ch : TensorChallenges EF} {t idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow (queryRows proof t) o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t) o.batch o.matrix).size = o.width)
    (hsib : ∀ r < numRounds params shape, m.ext.toModel (sibling proof r t) =
      (wordT m params shape wf w points values ch.schedule ch.betas r).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - r) ((idx >>> r) ^^^ 1)))
    {i : ℕ} (hi : i < numRounds params shape) :
    (checkQueryTensor (F := F) params shape (levelOpeningsOf params shape) points values proof ch
      t idx).rows.getD i (0, 0) =
      (rep m ((wordT m params shape wf w points values ch.schedule ch.betas i).eval
          (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
            (logMaxHeight params.logBlowup shape - i) (2 * (idx >>> (i + 1))))),
        rep m ((wordT m params shape wf w points values ch.schedule ch.betas i).eval
          (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
            (logMaxHeight params.logBlowup shape - i) (2 * (idx >>> (i + 1)) + 1)))) := by
  simp only [checkQueryTensor]
  rw [List.getD_eq_getElem?_getD, Arith.getElem?_foldChain_snd _ _ _ _ _ hi, Option.getD_some]
  have hpair := Arith.toModel_placeRow m
    (Fri.foldChain (F := F) (logMaxHeight params.logBlowup shape)
      (reducedOpeningsTensor (F := F) (logMaxHeight params.logBlowup shape)
        (numRounds params shape) (levelOpeningsOf params shape) ch.schedule points values
        (queryRows proof t) idx)
      (fun i => sibling proof i t) ch.betas idx i).1
    (sibling proof i t) (idx >>> i)
  rw [toModel_foldChain_tensor hst ch.schedule ch.betas hidx hrows hsize hsib hi.le,
    hsib i hi, placeRow_eval (modelParams m params shape wf), Prod.mk.injEq] at hpair
  exact Prod.ext (hinj (hpair.1.trans (toModel_rep m _).symm))
    (hinj (hpair.2.trans (toModel_rep m _).symm))

end BinaryQuery

end HonestTensor

end Cryptix.CertiFRI.Exec
