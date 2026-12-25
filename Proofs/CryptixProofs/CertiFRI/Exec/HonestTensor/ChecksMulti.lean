import CryptixProofs.CertiFRI.Exec.HonestTensor.Checks

/-!
# Completeness under tensor batching: the checks of a query, folding by `2 ^ a`

What the multi-arity tensor-batched verifier (`Fri.verifyFromTensorWithSchedule`)
computes for one query on the proof of the honest prover, for a schedule of
arities whose rounds have positive arities summing to at most the log-size of
the first domain (as `Fri.scheduleValid` requires).

* `HonestTensor.placeRowMulti_siblingsM`: the row the verifier reconstructs
  from the value folded so far and the honest sibling values is the row of the
  matrix the prover committed to.
* `HonestTensor.toModel_foldChainMulti_honest`: the fold chain walks `wordM`.
* `HonestTensor.checkQueryTensorMulti_ok`: every check of the query passes.
* `HonestTensor.rows_checkQueryTensorMulti`: the rows of the fold chain are the
  committed rows.

## What is assumed

The statement is honest; the query index is an index of the first domain; the
opened rows are the committed rows, with the widths of their matrices; the
sibling values are the honest ones (`siblingsM`); `m.ext.toModel` is injective.
-/

namespace Cryptix.CertiFRI.Exec

open Fri Polynomial

namespace HonestTensor

section MultiQuery

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] {m : FieldModel F EF K} {params : FriParams} {shape : ClaimShape}
  {arities : List ℕ} {wf : WellFormed m params shape} {w : Committed F K}
  {points values : Array EF} {InputProof CommitProof : Type}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- An index, shifted by `c`, is its group at the shift `c + a` times `2 ^ a`
plus its position in the group. -/
theorem shiftRight_eq_group (idx c a : ℕ) :
    idx >>> c = (idx >>> (c + a)) * 2 ^ a + (idx >>> c) % 2 ^ a := by
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (idx >>> c) a, Nat.mul_comm]
  exact (Nat.div_add_mod _ _).symm

/-- **The reconstructed row is the committed row.** If the value folded so far
is the representation of the value of `G` at the query's point of level
`cum i`, the row the verifier places from it and the honest sibling values is
row `idx >>> (cum i + a)` of the matrix of the round. -/
theorem placeRowMulti_siblingsM (hinj : Function.Injective m.ext.toModel) (G : K[X]) (i idx : ℕ)
    {v : EF}
    (hv : m.ext.toModel v = G.eval (pointOfIndex (modelParams m params shape wf).ω
      (modelParams m params shape wf).n
      (logMaxHeight params.logBlowup shape - cumLogArity arities i)
      (idx >>> cumLogArity arities i))) :
    placeRowMulti (2 ^ arities.getD i 1) v (siblingsM m params shape arities wf G i idx)
        ((idx >>> cumLogArity arities i) % 2 ^ arities.getD i 1) =
      (roundMatrixMulti m params shape arities wf G i).row
        (idx >>> (cumLogArity arities i + arities.getD i 1)) := by
  set a := arities.getD i 1
  set c := cumLogArity arities i
  set g := idx >>> (c + a)
  set k := (idx >>> c) % 2 ^ a
  have hk : k < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have hgk : idx >>> c = g * 2 ^ a + k := shiftRight_eq_group idx c a
  have hsib : ∀ j (hj : j < 2 ^ a - 1),
      (siblingsM m params shape arities wf G i idx).getD j 0 =
        rep m (G.eval (pointOfIndex (modelParams m params shape wf).ω
          (modelParams m params shape wf).n (logMaxHeight params.logBlowup shape - c)
          (g * 2 ^ a + if j < k then j else j + 1))) := by
    intro j hj
    rw [siblingsM, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj,
      Option.getD_some]
  unfold placeRowMulti roundMatrixMulti
  refine Array.ext (by rw [Array.size_ofFn, Array.size_ofFn]) fun r h1 _ => ?_
  rw [Array.size_ofFn] at h1
  simp only [Array.getElem_ofFn]
  split_ifs with h0 h1'
  · subst h0
    refine hinj ((hv.trans ?_).trans (toModel_rep m _).symm)
    rw [hgk]
  · rw [hsib r (by omega)]
    simp only [h1', ↓reduceIte]
    rfl
  · have hn : ¬ (r - 1 < k) := by omega
    rw [hsib (r - 1) (by omega)]
    simp only [hn, ↓reduceIte]
    rw [show r - 1 + 1 = r by omega]

/-- The rows of the multi-arity fold chain: round `k` holds the row placed from
the value after `k` rounds. -/
theorem getElem?_foldChainMulti_snd (n : ℕ) (ros : Array EF) (sibs : ℕ → Array EF)
    (betas : Array EF) (idx : ℕ) :
    ∀ {k j : ℕ}, k < j →
      (foldChainMulti (F := F) n arities ros sibs betas idx j).2[k]? =
        some (placeRowMulti (2 ^ arities.getD k 1)
          (foldChainMulti (F := F) n arities ros sibs betas idx k).1 (sibs k)
          ((idx >>> cumLogArity arities k) % 2 ^ arities.getD k 1)) := by
  have hlen : ∀ j, (foldChainMulti (F := F) n arities ros sibs betas idx j).2.length = j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [foldChainMulti, List.length_append, ih, List.length_singleton]
  intro k j hkj
  induction j with
  | zero => cases hkj
  | succ j ih =>
    simp only [foldChainMulti]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | rfl
    · rw [List.getElem?_append_left (by rw [hlen]; exact hlt), ih hlt]
    · rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
      rfl

/-- The reduced openings of a query of the multi-arity verifier, read in `K`,
are the values of the `tensorPoly`s of the levels `cumLogArity arities r`. -/
theorem toModel_reducedOpeningsTensorMulti_honest
    (hst : HonestStatement m params shape wf w points values) (sched : TensorSchedule EF)
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    {rows : Array (Array (Array F))} {idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow rows o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow rows o.batch o.matrix).size = o.width)
    {r : ℕ} (hr : r ≤ arities.length) :
    m.ext.toModel ((reducedOpeningsTensorMulti (F := F) (logMaxHeight params.logBlowup shape)
        arities (levelOpeningsMultiOf params shape arities) sched points values rows
        idx).getD r 0) =
      (tensorPoly m params shape wf w points values sched (cumLogArity arities r)).eval
        (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
          ((modelParams m params shape wf).n - cumLogArity arities r)
          (idx >>> cumLogArity arities r)) := by
  have hlt : r < arities.length + 1 := Nat.lt_succ_of_le hr
  rw [← toModel_reducedOpeningTensor_level hst sched hidx hrows hsize
    ((cumLogArity_le_sum arities r).trans hsum)]
  simp only [reducedOpeningsTensorMulti, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt,
    ↓reduceDIte, Option.getD_some, levelOpeningsMultiOf_eq params shape arities hr]

/-- **The multi-arity fold chain walks the polynomials of the honest prover.**
For a query whose opened rows are the committed ones and whose sibling values
are the honest ones, the fold chain after `i` rounds is the value of
`wordM … i` at the query's point of level `cumLogArity arities i`. -/
theorem toModel_foldChainMulti_honest (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values) (sched : TensorSchedule EF)
    (betas : Array EF)
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    {rows : Array (Array (Array F))} {sibs : ℕ → Array EF} {idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow rows o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow rows o.batch o.matrix).size = o.width)
    (hsibs : ∀ k < arities.length, sibs k =
      siblingsM m params shape arities wf
        (wordM m params shape arities wf w points values sched betas k) k idx) :
    ∀ i ≤ arities.length,
      m.ext.toModel (foldChainMulti (F := F) (logMaxHeight params.logBlowup shape) arities
          (reducedOpeningsTensorMulti (F := F) (logMaxHeight params.logBlowup shape) arities
            (levelOpeningsMultiOf params shape arities) sched points values rows idx)
          sibs betas idx i).1 =
        (wordM m params shape arities wf w points values sched betas i).eval
          (pointOfIndex (modelParams m params shape wf).ω (modelParams m params shape wf).n
            ((modelParams m params shape wf).n - cumLogArity arities i)
            (idx >>> cumLogArity arities i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact toModel_reducedOpeningsTensorMulti_honest hst sched hsum hidx hrows hsize
      (Nat.zero_le _)
  | succ i ih =>
    intro hi
    have hi' : i < arities.length := hi
    have hprev := ih hi'.le
    have hget : arities.getD i 1 = arities[i] := List.getD_eq_getElem _ _ hi'
    have hcum : cumLogArity arities (i + 1) = cumLogArity arities i + arities.getD i 1 := by
      rw [cumLogArity_succ arities hi', hget]
    have hka : cumLogArity arities i + arities.getD i 1 ≤ logMaxHeight params.logBlowup shape :=
      hcum ▸ (cumLogArity_le_sum arities (i + 1)).trans hsum
    have hrow := placeRowMulti_siblingsM (arities := arities) (wf := wf) hinj
      (wordM m params shape arities wf w points values sched betas i) i idx hprev
    simp only [foldChainMulti]
    rw [m.ext.map_add, m.ext.map_mul, hsibs i hi', hrow,
      toModel_foldRowMulti m _ _ _ _ _ _ hka, toModel_fieldPowTwo,
      toModel_reducedOpeningsTensorMulti_honest hst sched hsum hidx hrows hsize hi,
      foldRowMultiM_eq_eval_iterFold wf.prim _ _ _ _
        (wordM m params shape arities wf w points values sched betas i) _ hka]
    · simp only [wordM, honestPolyMulti, eval_add, eval_mul, eval_C]
      rw [hcum]
      rfl
    · intro r hr
      simp only [roundMatrixMulti, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_ofFn, dite_eq_left hr, Option.map_some, Option.getD_some, toModel_rep]
      rfl

/-- **Every check of a multi-arity query passes.** -/
theorem checkQueryTensorMulti_ok (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hsum : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    {proof : FriProof F EF D InputProof CommitProof} {ch : TensorChallenges EF} {t idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow (queryRows proof t) o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t) o.batch o.matrix).size = o.width)
    (hsibs : ∀ k < arities.length, siblingsMulti proof k t =
      siblingsM m params shape arities wf
        (wordM m params shape arities wf w points values ch.schedule ch.betas k) k idx)
    (hfinal : polyOfCoeffs (proof.finalPoly.toList.map m.ext.toModel) =
      wordM m params shape arities wf w points values ch.schedule ch.betas arities.length) :
    (checkQueryTensorMulti (F := F) params shape arities
      (levelOpeningsMultiOf params shape arities) points values proof ch t idx).ok = true := by
  have hsum' : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
  have hR : arities.sum = numRounds params shape := by
    unfold numRounds
    omega
  simp only [checkQueryTensorMulti, Bool.and_eq_true]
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
      rw [m.ext.beq_iff, toModel_reducedOpeningsTensorMulti_honest hst ch.schedule hsum' hidx
        hrows hsize le_rfl, cumLogArity_length, hR, tensorPoly_eq_zero hst ch.schedule h0,
        eval_zero, m.ext.map_zero]
    · left
      simpa using h0
  · rw [m.ext.beq_iff, toModel_foldChainMulti_honest hinj hst ch.schedule ch.betas hsum'
      hidx hrows hsize hsibs _ le_rfl, m.ext.horner_eq_eval, m.embed,
      toModel_domainPoint m params shape wf (j := arities.sum) hsum', hfinal,
      cumLogArity_length]
    rfl

/-- **The rows of a multi-arity query are the committed rows**: the row of
round `i` is row `idx >>> cumLogArity arities (i + 1)` of the matrix the prover
committed to in round `i`. -/
theorem rows_checkQueryTensorMulti (hinj : Function.Injective m.ext.toModel)
    (hst : HonestStatement m params shape wf w points values)
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape)
    {proof : FriProof F EF D InputProof CommitProof} {ch : TensorChallenges EF} {t idx : ℕ}
    (hidx : idx < 2 ^ logMaxHeight params.logBlowup shape)
    (hrows : ∀ o ∈ openingRefs params.logBlowup shape,
      openedRow (queryRows proof t) o.batch o.matrix =
        w.row o.batch o.matrix (idx >>> (logMaxHeight params.logBlowup shape - o.logHeight)))
    (hsize : ∀ o ∈ openingRefs params.logBlowup shape,
      (openedRow (queryRows proof t) o.batch o.matrix).size = o.width)
    (hsibs : ∀ k < arities.length, siblingsMulti proof k t =
      siblingsM m params shape arities wf
        (wordM m params shape arities wf w points values ch.schedule ch.betas k) k idx)
    {i : ℕ} (hi : i < arities.length) :
    (checkQueryTensorMulti (F := F) params shape arities
      (levelOpeningsMultiOf params shape arities) points values proof ch t idx).rows.getD i #[] =
      (roundMatrixMulti m params shape arities wf
        (wordM m params shape arities wf w points values ch.schedule ch.betas i) i).row
        (idx >>> cumLogArity arities (i + 1)) := by
  have hget : arities.getD i 1 = arities[i] := List.getD_eq_getElem _ _ hi
  have hcum : cumLogArity arities (i + 1) = cumLogArity arities i + arities.getD i 1 := by
    rw [cumLogArity_succ arities hi, hget]
  simp only [checkQueryTensorMulti]
  rw [List.getD_eq_getElem?_getD, getElem?_foldChainMulti_snd _ _ _ _ _ hi, Option.getD_some,
    hsibs i hi, hcum]
  exact placeRowMulti_siblingsM hinj _ i idx
    (toModel_foldChainMulti_honest hinj hst ch.schedule ch.betas hsum hidx hrows hsize
      hsibs i hi.le)

end MultiQuery

end HonestTensor

end Cryptix.CertiFRI.Exec
