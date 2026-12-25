import CryptixProofs.CertiFRI.Exec.Arith
import CryptixProofs.CertiFRI.Exec.Stark.HidingSponge

/-!
# The binary hiding verifiers are the multi-arity ones at arity one

The binary verifiers fold by two in every round (`Fri.verifyFromTensor`); the multi-arity ones
fold by the canonical schedule `scheduleOfShape` (`Fri.verifyFromTensorMultiArity`). When the
largest allowed log-arity is one the schedule is `List.replicate (numRounds params shape) 1`
(`scheduleOfShape_binary`), and the two verifiers compute the same thing:

* the shape checks agree: the multi-arity check adds `scheduleValid`, which holds for the
  canonical schedule of every shape the binary check accepts, and checks each round's arity and
  sibling count against the schedule, which is the binary check of every round;
* the transcripts agree: after the final polynomial the multi-arity verifier absorbs
  `Val::from_usize(1)` (`fieldOfNat 1`) per round, the binary one the field's `1`;
* the query checks agree: a binary round of the multi-arity fold chain reconstructs the row
  `#[e₀, e₁]` of the binary fold chain and folds it with `foldRow`, and the commitment of round
  `i` is a matrix of width `2 ^ 1` at height `n - (i + 1)`.

So `verifyFromTensor = verifyFromTensorMultiArity` whenever `maxLogArity = 1` and
`fieldOfNat 1 = 1` in the base field (`verifyFromTensor_eq_multiArity`), and the hiding
verifiers of `Cryptix/CertiFRI/Stark/VerifierZk.lean` built on them agree as well. Over Goldilocks
`fieldOfNat 1 = 1` holds (`P3/GoldilocksExt3JohnsonZkBinClosed.lean`).

## Main results

* `Fri.verifyFromTensor_eq_multiArity`, `Fri.verifyClaimsFromTensor_eq_multiArity`.
* `Stark.checkAfterChallengesTensorZk_eq_multiArity`, `Stark.verifyTensorZk_eq_multiArity`,
  `Stark.shardOkTensorZk_eq_multiArity`, `Stark.verifyBatchTensorZk_eq_multiArity`.
* `verifyTensorPrunedSpongeAcceptsZk_eq_multiArity`,
  `batchTensorPrunedSpongeAcceptsZk_eq_multiArity`: the binary hiding verifiers against a
  sponge oracle are the multi-arity ones, so the multi-arity soundness experiments, run and
  unpruning lemmas, and state functions serve the binary verifiers.
-/

namespace Cryptix.CertiFRI.Fri

/-! ## The binary schedule -/

/-- The first `i` rounds of `R` binary rounds fold `min i R` bits. -/
theorem cumLogArity_replicate_one : ∀ R i : ℕ, cumLogArity (List.replicate R 1) i = min i R
  | 0, i => by simp [cumLogArity]
  | R + 1, 0 => by rw [cumLogArity_zero, Nat.zero_min]
  | R + 1, i + 1 => by
    rw [List.replicate_succ, cumLogArity_cons_succ, cumLogArity_replicate_one R i]
    omega

/-- Every round of the binary schedule, and every round past its end, has log-arity one. -/
theorem getD_replicate_one (R i : ℕ) : (List.replicate R 1).getD i 1 = 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < R
  · have h' : i < (List.replicate R 1).length := by rw [List.length_replicate]; exact h
    rw [List.getElem?_eq_getElem h', List.getElem_replicate, Option.getD_some]
  · have h' : (List.replicate R 1).length ≤ i := by rw [List.length_replicate]; omega
    rw [List.getElem?_eq_none h', Option.getD_none]

/-- The binary schedule folds `R` bits in all. -/
theorem sum_replicate_one (R : ℕ) : (List.replicate R 1).sum = R := by
  rw [← cumLogArity_length, cumLogArity_replicate_one, List.length_replicate, Nat.min_self]

/-! ## One binary round of the multi-arity fold chain -/

/-- `x ^ (2 ^ 1)` by repeated squaring is `x * x`. -/
theorem fieldPowTwo_one {F : Type} [FieldOps F] (x : F) : fieldPowTwo x 1 = x * x := rfl

private theorem array_two_ext {α : Type} {a : Array α} {x y : α} (hs : a.size = 2)
    (h0 : a[0]'(by omega) = x) (h1 : a[1]'(by omega) = y) : a = #[x, y] := by
  refine Array.ext (by simp [hs]) fun j _ hj₂ => ?_
  rcases j with _ | _ | j
  · simpa using h0
  · simpa using h1
  · simp at hj₂

/-- The row of a binary round of the multi-arity fold chain is the row of the binary fold
chain: the folded value and the one sibling, placed by the low bit of the index. -/
theorem placeRowMulti_two {EF : Type} [FieldOps EF] (folded : EF) (sibs : Array EF)
    (index : ℕ) :
    placeRowMulti (2 ^ 1) folded sibs (index % 2 ^ 1) =
      #[(placeRow folded (sibs.getD 0 0) index).1, (placeRow folded (sibs.getD 0 0) index).2] := by
  rw [Nat.pow_one]
  rcases Nat.mod_two_eq_zero_or_one index with h | h
  · have hp : placeRow folded (sibs.getD 0 0) index = (folded, sibs.getD 0 0) := by
      unfold placeRow
      rw [ite_eq_left h]
    rw [hp, h]
    refine array_two_ext ?_ ?_ ?_ <;> simp [placeRowMulti]
  · have hp : placeRow folded (sibs.getD 0 0) index = (sibs.getD 0 0, folded) := by
      unfold placeRow
      rw [ite_eq_right (show ¬ index % 2 = 0 by omega)]
    rw [hp, h]
    refine array_two_ext ?_ ?_ ?_ <;> simp [placeRowMulti]

/-- Folding a row of two entries by one bit is `foldRow` at the point of its first entry. -/
theorem foldRowMulti_one_pair {F EF : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] (n cur g : ℕ) (beta a b : EF) :
    foldRowMulti (F := F) n 1 cur g beta #[a, b] =
      foldRow beta (domainPoint (F := F) n cur (2 * g)) a b := by
  simp [foldRowMulti, Array.getD]

/-- **The multi-arity fold chain on the binary schedule is the binary fold chain**, its rows
`(e₀, e₁)` read as `#[e₀, e₁]`. -/
theorem foldChainMulti_replicate_one {F EF : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] (n R : ℕ) (ros : Array EF) (sibs : ℕ → Array EF) (betas : Array EF)
    (index : ℕ) :
    ∀ i, i ≤ R →
      foldChainMulti (F := F) n (List.replicate R 1) ros sibs betas index i =
        ((foldChain (F := F) n ros (fun j => (sibs j).getD 0 0) betas index i).1,
          (foldChain (F := F) n ros (fun j => (sibs j).getD 0 0) betas index i).2.map
            fun p => #[p.1, p.2])
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := foldChainMulti_replicate_one (F := F) n R ros sibs betas index i (by omega)
    have ih1 : (foldChainMulti (F := F) n (List.replicate R 1) ros sibs betas index i).1 =
        (foldChain (F := F) n ros (fun j => (sibs j).getD 0 0) betas index i).1 :=
      congrArg Prod.fst ih
    have ih2 : (foldChainMulti (F := F) n (List.replicate R 1) ros sibs betas index i).2 =
        (foldChain (F := F) n ros (fun j => (sibs j).getD 0 0) betas index i).2.map
          fun p => #[p.1, p.2] :=
      congrArg Prod.snd ih
    have hc : cumLogArity (List.replicate R 1) i = i := by
      rw [cumLogArity_replicate_one]; omega
    simp only [foldChainMulti, foldChain]
    rw [ih1, ih2, getD_replicate_one, hc, placeRowMulti_two, foldRowMulti_one_pair,
      fieldPowTwo_one, List.map_append, List.map_cons, List.map_nil]

/-! ## The query checks -/

/-- The sibling of a binary round is the one sibling of the round's sibling array. -/
theorem sibling_eq_siblingsMulti {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] {InputProof CommitProof : Type}
    (proof : FriProof F EF D InputProof CommitProof) (i t : ℕ) :
    sibling proof i t = (siblingsMulti proof i t).getD 0 0 := by
  unfold sibling siblingsMulti
  cases proof.commitPhaseOpenings[i]? <;> rfl

/-- On the binary schedule the reduced openings of the multi-arity verifier are those of the
binary verifier: round `r` reads level `cumLogArity r = r`. -/
theorem reducedOpeningsTensorMulti_replicate_one {F EF : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] (n R : ℕ) (levels : ℕ → List OpeningRef)
    (sched : TensorSchedule EF) (points values : Array EF) (rows : Array (Array (Array F)))
    (index : ℕ) :
    reducedOpeningsTensorMulti (F := F) n (List.replicate R 1) levels sched points values rows
        index =
      reducedOpeningsTensor (F := F) n R levels sched points values rows index := by
  unfold reducedOpeningsTensorMulti reducedOpeningsTensor
  refine Array.ext (by simp) fun j h1 _ => ?_
  have hj : j ≤ R := by simp at h1; omega
  simp only [Array.getElem_ofFn]
  rw [cumLogArity_replicate_one, Nat.min_eq_left hj]

/-- On the binary schedule the opening groups of round `r` are those of level `r`. -/
theorem levelArr_replicate_one (lb : ℕ) (shape : ClaimShape) (n R : ℕ) :
    (Array.ofFn (n := (List.replicate R 1).length + 1) fun r =>
        levelOpenings lb shape n (cumLogArity (List.replicate R 1) r.val)) =
      Array.ofFn (n := R + 1) fun j => levelOpenings lb shape n j.val := by
  refine Array.ext (by simp) fun j h1 _ => ?_
  have hj : j ≤ R := by simp at h1; omega
  simp only [Array.getElem_ofFn]
  rw [cumLogArity_replicate_one, Nat.min_eq_left hj]

/-- **One query of the multi-arity verifier on the binary schedule is one query of the binary
verifier**: same verdict, and the rows of the fold chain are the binary rows as arrays. -/
theorem checkQueryTensorMulti_replicate_one {F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (levels : ℕ → List OpeningRef) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (ch : TensorChallenges EF) (t index : ℕ) :
    checkQueryTensorMulti (F := F) params shape (List.replicate (numRounds params shape) 1) levels
        points values proof ch t index =
      { ok := (checkQueryTensor (F := F) params shape levels points values proof ch t index).ok
        rows := (checkQueryTensor (F := F) params shape levels points values proof ch t
          index).rows.map fun p => #[p.1, p.2] } := by
  have hlen : (List.replicate (numRounds params shape) 1).length = numRounds params shape := by
    simp
  unfold checkQueryTensorMulti checkQueryTensor
  dsimp only
  rw [reducedOpeningsTensorMulti_replicate_one, hlen, sum_replicate_one,
    foldChainMulti_replicate_one _ _ _ _ _ _ _ (Nat.le_refl _)]
  simp only [sibling_eq_siblingsMulti]

/-- After `rounds` rounds a binary query holds `rounds` rows. -/
theorem length_checkQueryTensor_rows {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] {InputProof CommitProof : Type} (params : FriParams) (shape : ClaimShape)
    (levels : ℕ → List OpeningRef) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (ch : TensorChallenges EF) (t index : ℕ) :
    (checkQueryTensor (F := F) params shape levels points values proof ch t index).rows.length =
      numRounds params shape := by
  simp only [checkQueryTensor, Cryptix.CertiFRI.Exec.Arith.length_foldChain_snd]

/-- The queries of the multi-arity verifier on the binary schedule, as those of the binary
verifier. -/
theorem ofFn_checkQueryTensorMulti_replicate_one {F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (levels : ℕ → List OpeningRef) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (ch : TensorChallenges EF) :
    (Array.ofFn (n := params.numQueries) fun t =>
        checkQueryTensorMulti (F := F) params shape (List.replicate (numRounds params shape) 1)
          levels points values proof ch t.val (ch.indices.getD t.val 0)) =
      (Array.ofFn (n := params.numQueries) fun t =>
        checkQueryTensor (F := F) params shape levels points values proof ch t.val
          (ch.indices.getD t.val 0)).map fun r =>
        ({ ok := r.ok, rows := r.rows.map fun p => #[p.1, p.2] } : QueryResultMulti EF) := by
  refine Array.ext (by simp) fun t _ _ => ?_
  simp only [Array.getElem_ofFn, Array.getElem_map]
  exact checkQueryTensorMulti_replicate_one params shape levels points values proof ch t
    (ch.indices.getD t 0)

theorem all_map_ok {EF : Type} (as : Array (QueryResult EF)) :
    (as.map fun r => ({ ok := r.ok, rows := r.rows.map fun p => #[p.1, p.2] } :
      QueryResultMulti EF)).all (·.ok) = as.all (·.ok) := by
  rw [Bool.eq_iff_iff, Array.all_eq_true_iff_forall_mem, Array.all_eq_true_iff_forall_mem]
  constructor
  · intro h r hr
    exact h _ (Array.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp hx
    exact h r hr

theorem rows_map_pairs {EF : Type} (as : Array (QueryResult EF)) :
    (as.map fun r => ({ ok := r.ok, rows := r.rows.map fun p => #[p.1, p.2] } :
      QueryResultMulti EF)).map (·.rows) =
      (as.map (·.rows)).map fun l => l.map fun p => #[p.1, p.2] := by
  refine Array.ext (by simp) fun i _ _ => ?_
  simp only [Array.getElem_map]

/-- Every query of an array of `R`-round query results has `R` rows. -/
theorem lt_length_getD_rows {EF : Type} {q R : ℕ} (f : Fin q → QueryResult EF)
    (hf : ∀ t, (f t).rows.length = R) :
    ∀ t, t < q → ∀ i, i < R → i < (((Array.ofFn f).map (·.rows)).getD t []).length := by
  intro t ht i hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn, dite_eq_left ht]
  simpa [hf] using hi

/-! ## The commitments of the folding rounds -/

theorem getD_map_pairs {EF : Type} [FieldOps EF] (rows : Array (List (EF × EF))) (t i : ℕ)
    (h : i < (rows.getD t []).length) :
    ((rows.map fun l => l.map fun p => #[p.1, p.2]).getD t []).getD i #[] =
      #[((rows.getD t []).getD i (0, 0)).1, ((rows.getD t []).getD i (0, 0)).2] := by
  have hm : (rows.map fun l => l.map fun p => #[p.1, p.2]).getD t [] =
      (rows.getD t []).map fun p => #[p.1, p.2] := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases rows[t]? <;> rfl
  rw [hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

/-- **The commitment checks of the binary schedule are the binary commitment checks**, when
every query holds a row for every round: round `i` commits a matrix of width `2 ^ 1` at height
`n - (i + 1)`, opened at the index shifted by `i + 1`. -/
theorem commitChecksMulti_replicate_one {EF D : Type} [FieldOps EF] (friMmcs : Mmcs EF D)
    (q n R : ℕ) (commits : Array D) (openings : Array (CommitPhaseStep EF friMmcs.MultiProof))
    (indices : Array ℕ) (rows : Array (List (EF × EF)))
    (hlen : ∀ t, t < q → ∀ i, i < R → i < (rows.getD t []).length) :
    commitChecksMulti friMmcs q n (List.replicate R 1) commits openings indices
        (rows.map fun l => l.map fun p => #[p.1, p.2]) =
      commitChecks friMmcs q n R commits openings indices rows := by
  unfold commitChecksMulti commitChecks
  rw [List.length_replicate, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [List.mem_range] at hi
  have hcum : cumLogArity (List.replicate R 1) (i + 1) = i + 1 := by
    rw [cumLogArity_replicate_one]; omega
  have hrow : (Array.ofFn (n := q) fun t =>
        #[((rows.map fun l => l.map fun p => #[p.1, p.2]).getD t.val []).getD i #[]]) =
      Array.ofFn (n := q) fun t =>
        #[#[((rows.getD t.val []).getD i (0, 0)).1, ((rows.getD t.val []).getD i (0, 0)).2]] := by
    refine Array.ext (by simp) fun t ht _ => ?_
    have htq : t < q := by simpa using ht
    simp only [Array.getElem_ofFn]
    rw [getD_map_pairs rows t i (hlen t htq i hi)]
  cases commits[i]? with
  | none => exact Iff.rfl
  | some root =>
    cases openings[i]? with
    | none => exact Iff.rfl
    | some opening =>
      dsimp only
      rw [getD_replicate_one, hcum, hrow, Nat.pow_one 2, Nat.sub_add_eq n i 1]

/-! ## The verifier -/

/-- The checks after the challenges agree on the binary schedule. -/
theorem verifyWithTensorMulti_replicate_one {F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (params : FriParams) (shape : ClaimShape) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (ch : TensorChallenges EF) :
    verifyWithTensorMulti inputMmcs friMmcs params shape (List.replicate (numRounds params shape) 1)
        commitments points values proof ch =
      verifyWithTensor inputMmcs friMmcs params shape commitments points values proof ch := by
  unfold verifyWithTensorMulti verifyWithTensor
  dsimp only
  rw [levelArr_replicate_one, ofFn_checkQueryTensorMulti_replicate_one, all_map_ok,
    rows_map_pairs, commitChecksMulti_replicate_one]
  exact lt_length_getD_rows _ fun t => length_checkQueryTensor_rows _ _ _ _ _ _ _ _ _

/-- The final message of the binary schedule is the binary final message, when the base
field's `fieldOfNat 1` is its `1`. -/
theorem finalMessageMulti_replicate_one {F EF D : Type} [FieldOps F] [FieldOps EF]
    (hone : (fieldOfNat 1 : F) = 1) (R : ℕ) (finalPoly : Array EF) :
    finalMessageMulti (F := F) (D := D) (List.replicate R 1) finalPoly =
      finalMessage (F := F) (D := D) R finalPoly := by
  unfold finalMessageMulti finalMessage
  rw [List.map_replicate, hone]

/-- The transcripts agree on the binary schedule. -/
theorem transcriptFromTensorMulti_replicate_one {σ F EF D : Type} [FieldOps F] [FieldOps EF]
    [Inhabited D] (hone : (fieldOfNat 1 : F) = 1) (chal : Challenger σ F EF D) (s : σ)
    (params : FriParams) (shape : ClaimShape) (values : Array EF) {InputProof CommitProof : Type}
    (proof : FriProof F EF D InputProof CommitProof) :
    transcriptFromTensorMulti chal s params shape (List.replicate (numRounds params shape) 1)
        values proof =
      transcriptFromTensor chal s params shape values proof := by
  unfold transcriptFromTensorMulti transcriptFromTensor transcriptTailTensorMulti
    transcriptTailTensor
  dsimp only
  rw [finalMessageMulti_replicate_one hone, List.length_replicate]

theorem shapeOk_eq_false_of_flatten_nil {F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] {InputProof CommitProof : Type} {params : FriParams}
    {shape : ClaimShape} (hne : shape.flatten = []) (commitments : Array D)
    (points values : Array EF) (proof : FriProof F EF D InputProof CommitProof) :
    shapeOk (F := F) params shape commitments points values proof = false := by
  unfold shapeOk
  simp [hne]

theorem shapeOkMultiArity_eq_false_of_flatten_nil {F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] {InputProof CommitProof : Type} {params : FriParams}
    {shape : ClaimShape} (hne : shape.flatten = []) (arities : List ℕ) (commitments : Array D)
    (points values : Array EF) (proof : FriProof F EF D InputProof CommitProof) :
    shapeOkMultiArity (F := F) arities params shape commitments points values proof = false := by
  unfold shapeOkMultiArity
  simp [hne]

/-- **The shape checks agree on the binary schedule**, for a non-empty shape and
`maxLogArity = 1`. -/
theorem shapeOkMultiArity_replicate_one {F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] {InputProof CommitProof : Type} {params : FriParams}
    {shape : ClaimShape} (hbin : params.maxLogArity = 1) (hne : shape.flatten ≠ [])
    (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) :
    shapeOkMultiArity (F := F) (List.replicate (numRounds params shape) 1) params shape
        commitments points values proof =
      shapeOk (F := F) params shape commitments points values proof := by
  have hsv : (∀ m ∈ shape.flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup) →
      scheduleValid params shape (List.replicate (numRounds params shape) 1) = true := by
    intro hfin
    rw [← scheduleOfShape_binary hbin hne]
    exact scheduleValid_scheduleOfShape (by omega) hne hfin
  rw [Bool.eq_iff_iff]
  unfold shapeOkMultiArity shapeOk
  simp only [Bool.and_eq_true, and_assoc, List.length_replicate]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    have hsz : proof.commitPhaseOpenings.size = numRounds params shape := beq_iff_eq.mp h12
    refine ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro o ho
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
    have h := List.all_eq_true.mp h13 i (List.mem_range.mpr (by omega))
    simp only [Array.getElem?_eq_getElem hi, getD_replicate_one] at h
    exact h
  · rintro ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    have hsz : proof.commitPhaseOpenings.size = numRounds params shape := beq_iff_eq.mp h12
    have hfin : ∀ m ∈ shape.flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup := by
      intro m hm
      have h := List.all_eq_true.mp h4 m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    refine ⟨h1, h2, h3, h4, h5, hsv hfin, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16⟩
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < proof.commitPhaseOpenings.size := by rw [List.mem_range] at hi; omega
    have h := Array.all_eq_true_iff_forall_mem.mp h13 _ (Array.getElem_mem hi')
    simp only [Array.getElem?_eq_getElem hi', getD_replicate_one]
    exact h

/-- **The binary tensor-batched FRI verifier is the multi-arity one at `maxLogArity = 1`**, in
any base field in which `fieldOfNat 1 = 1`. -/
theorem verifyFromTensor_eq_multiArity {σ F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] {params : FriParams}
    (hbin : params.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (s : σ) (shape : ClaimShape)
    (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyFromTensor inputMmcs friMmcs chal s params shape commitments points values proof =
      verifyFromTensorMultiArity inputMmcs friMmcs chal s params shape commitments points values
        proof := by
  unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule verifyFromTensor
  by_cases hne : shape.flatten = []
  · rw [shapeOk_eq_false_of_flatten_nil hne, shapeOkMultiArity_eq_false_of_flatten_nil hne,
      Bool.false_and, Bool.false_and]
  · rw [scheduleOfShape_binary hbin hne, shapeOkMultiArity_replicate_one hbin hne,
      transcriptFromTensorMulti_replicate_one hone, verifyWithTensorMulti_replicate_one]

/-- `verifyFromTensor_eq_multiArity` on nested claims. -/
theorem verifyClaimsFromTensor_eq_multiArity {σ F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] {params : FriParams}
    (hbin : params.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (s : σ)
    (claims : Array (CommitmentOpening EF D))
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyClaimsFromTensor inputMmcs friMmcs chal s params claims proof =
      verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s params claims proof := by
  unfold verifyClaimsFromTensor verifyClaimsFromTensorMultiArity
  rw [verifyFromTensor_eq_multiArity hbin hone]

end Cryptix.CertiFRI.Fri

namespace Cryptix.CertiFRI.Stark

/-! ## The hiding verifiers -/

/-- The checks after the lookup challenges of a hiding proof agree at `maxLogArity = 1`. -/
theorem checkAfterChallengesTensorZk_eq_multiArity {σ F EF D : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D)
    (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1) :
    checkAfterChallengesTensorZk inputMmcs friMmcs chal sys =
      checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs chal sys := by
  funext proof s beta gamma acc
  unfold checkAfterChallengesTensorZk checkAfterChallengesTensorMultiArityZk
  simp only [Cryptix.CertiFRI.Fri.verifyClaimsFromTensor_eq_multiArity hbin hone]

/-- **The binary hiding verifier of one proof is the multi-arity one at `maxLogArity = 1`.** -/
theorem verifyTensorZk_eq_multiArity {σ F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] (hp : HidingParams) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1) (claims : Array (Array F))
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyTensorZk hp inputMmcs friMmcs chal init sys claims proof =
      verifyTensorMultiArityZk hp inputMmcs friMmcs chal init sys claims proof := by
  unfold verifyTensorZk verifyTensorMultiArityZk
  rw [checkAfterChallengesTensorZk_eq_multiArity inputMmcs friMmcs chal sys hbin hone]

/-- The check of one shard of a hiding batch agrees at `maxLogArity = 1`. -/
theorem shardOkTensorZk_eq_multiArity {σ F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [BEq D] (hp : HidingParams)
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D)
    (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1) :
    shardOkTensorZk hp inputMmcs friMmcs chal sys =
      shardOkTensorMultiArityZk hp inputMmcs friMmcs chal sys := by
  funext s beta gamma shard header proof
  unfold shardOkTensorZk shardOkTensorMultiArityZk
  rw [checkAfterChallengesTensorZk_eq_multiArity inputMmcs friMmcs chal sys hbin hone]

/-- **The binary hiding batch verifier is the multi-arity one at `maxLogArity = 1`.** -/
theorem verifyBatchTensorZk_eq_multiArity {σ F EF D : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [BEq D] (hp : HidingParams)
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ)
    (sys : System F D) (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1)
    (batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyBatchTensorZk hp inputMmcs friMmcs chal init sys batch =
      verifyBatchTensorMultiArityZk hp inputMmcs friMmcs chal init sys batch := by
  unfold verifyBatchTensorZk verifyBatchTensorMultiArityZk
  rw [shardOkTensorZk_eq_multiArity hp inputMmcs friMmcs chal sys hbin hone]

end Cryptix.CertiFRI.Stark

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle

/-! ## The hiding verifiers against an oracle -/

/-- **The binary single-shard hiding verifier against a sponge is the multi-arity one** at
`maxLogArity = 1`. -/
theorem verifyTensorPrunedSpongeAcceptsZk_eq_multiArity {F EF D K S : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
    (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
    (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) :
    verifyTensorPrunedSpongeAcceptsZk s₀ M sys prm ι f a =
      verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a := by
  unfold verifyTensorPrunedSpongeAcceptsZk verifyTensorMultiArityPrunedSpongeAcceptsZk
    verifyTensorPrunedAcceptsZk verifyTensorMultiArityPrunedAcceptsZk
  exact Cryptix.CertiFRI.Stark.verifyTensorZk_eq_multiArity _ _ _ _ _ _ hbin hone _ _

/-- **The binary hiding batch verifier against a sponge is the multi-arity one** at
`maxLogArity = 1`. -/
theorem batchTensorPrunedSpongeAcceptsZk_eq_multiArity {F EF D K S : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
    (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
    (hbin : sys.fri.maxLogArity = 1) (hone : (fieldOfNat 1 : F) = 1)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) :
    batchTensorPrunedSpongeAcceptsZk s₀ M sys prm ι f a =
      batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a := by
  unfold batchTensorPrunedSpongeAcceptsZk batchTensorMultiArityPrunedSpongeAcceptsZk
    batchTensorPrunedAcceptsZk batchTensorMultiArityPrunedAcceptsZk
  exact Cryptix.CertiFRI.Stark.verifyBatchTensorZk_eq_multiArity _ _ _ _ _ _ hbin hone _

end Cryptix.CertiFRI.Exec.Stark
