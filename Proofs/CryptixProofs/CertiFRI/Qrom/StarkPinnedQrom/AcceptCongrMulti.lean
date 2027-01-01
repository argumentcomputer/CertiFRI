import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.AcceptCongrBin

/-!
# Query-Completeness Congruence: Multi-Arity and Combined `batchPinnedPrunedSpongeAccepts`

Variable-arity query-completeness congruence (`checkAfterChallengesPinned_congr_multi`), the
concrete verifier query computation `batchComp` and its query bound `queryBound_batchComp`, and
the unified query-completeness congruence theorem `batchPinnedPrunedSpongeAccepts_congr_of_outcome`
covering both binary-arity and multi-arity pinned batch verification.
-/

namespace Cryptix.CertiFRI.Qrom

open scoped BigOperators
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark

section AcceptCongrMulti

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ### Multi-Arity Query-Completeness Congruence -/

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem commitChecksMulti_of_open' (friMmcs : Mmcs EF D_dig) {numQueries n : ℕ}
    {arities : List ℕ} {commits : Array D_dig}
    {openings : Array (CommitPhaseStep EF friMmcs.MultiProof)}
    {indices : Array ℕ} {rows : Array (List (Array EF))}
    (h : ∀ i < arities.length,
      ∃ (root : D_dig) (o : CommitPhaseStep EF friMmcs.MultiProof),
        commits[i]? = some root ∧ openings[i]? = some o ∧
        friMmcs.verifyMultiBatch root #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
          (Array.ofFn (n := numQueries) fun t =>
            indices.getD t.val 0 >>> cumLogArity arities (i + 1))
          (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
          o.openingProof = true) :
    commitChecksMulti friMmcs numQueries n arities commits openings indices rows = true := by
  simp only [commitChecksMulti, List.all_eq_true, List.mem_range]
  intro i hi
  obtain ⟨root, o, hroot, ho, hv⟩ := h i hi
  rw [hroot, ho]
  exact hv

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_transcriptTailMulti_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    {InputProof CommitProof : Type} (proof : FriProof F EF D_dig InputProof CommitProof)
    (i₀ : ℕ) {s : UStateTensor F EF D_dig}
    (h : UAtTensor ms s i₀ (ms i₀) false 0 0)
    (hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
    (hmC : ∀ i < arities.length,
      ms (i₀ + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hmF : ms (i₀ + 1 + arities.length) =
      finalMessageMulti arities proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hfinal : proof.finalPoly.size ≠ 0)
    (hans : ∀ j ≤ arities.length + 1,
      Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + j) =
        Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + j)) :
    transcriptTailTensorMulti (uChallengerTensor f₁ m) s params shape arities proof =
      transcriptTailTensorMulti (uChallengerTensor f₂ m) s params shape arities proof := by
  have hsched : TensorSchedule.sample (uChallengerTensor f₁ m) s (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) =
      TensorSchedule.sample (uChallengerTensor f₂ m) s (maxWidth shape)
        (maxOpeningsPerHeight params.logBlowup shape) := by
    unfold TensorSchedule.sample
    dsimp only
    have h1 := uChallengerTensor_sampleExtMany_congr m (tensorNumChallenges (maxWidth shape))
      h (by simpa using hans 0 (Nat.zero_le _))
    rw [h1]
    have hs1 := (h.sampleExtMany f₂ m (tensorNumChallenges (maxWidth shape))).2
    have h2 := uChallengerTensor_sampleExtMany_congr m
      (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
      hs1 (by simpa using hans 0 (Nat.zero_le _))
    rw [h2]
  obtain ⟨_, _, _, _, h1⟩ :=
    tensorSchedule_ufreeTensor f₂ m (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) i₀ hpos h
  have hcom := uChallengerTensor_commitPhase_congr (f₁ := f₁) (f₂ := f₂) m params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses i₀ arities.length h1 hmC
    (fun i hi => by
      rw [show i₀ + 1 + i = i₀ + (i + 1) by omega]
      exact hans (i + 1) (by omega))
  obtain ⟨_, _, nf, nb, h2⟩ :=
    commitPhase_ufreeTensor f₂ m params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses arities.length i₀ hmC h1
  have hne : finalMessageMulti (F := F) (D := D_dig) arities proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessageMulti, List.length_append, List.length_map, Array.length_toList,
      List.length_nil] at hlen
    omega
  have e : i₀ + arities.length + 1 = i₀ + 1 + arities.length :=
    Nat.add_right_comm i₀ arities.length 1
  have h3 := h2.observeAll_next f₂ m hne
  rw [e] at h3
  have hansF : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + 1 + arities.length) =
      Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + 1 + arities.length) := by
    have := hans (arities.length + 1) le_rfl
    rw [show i₀ + (arities.length + 1) = i₀ + 1 + arities.length by omega] at this
    exact this
  have hcw := uChallengerTensor_checkWitness_congr m h3 params.queryPowBits proof.queryPowWitness
    hmF hansF
  have h4 := (h3.checkWitness f₂ m params.queryPowBits proof.queryPowWitness hmF).2
  have hidx := uChallengerTensor_sampleIndices_congr m h4 (logMaxHeight params.logBlowup shape)
    params.numQueries hansF
  unfold transcriptTailTensorMulti
  dsimp only
  rw [hsched, hcom]
  have hobsAll_eq : ∀ s' l', (uChallengerTensor f₁ m).observeAll s' l' =
      (uChallengerTensor f₂ m).observeAll s' l' := fun _ _ => rfl
  simp only [hobsAll_eq] at hcw ⊢
  rw [hcw, hidx]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem commitRowTensor_congr_multi {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf₁ pf₂ : Compiled.MultiProof K D_dig P.batches P.queries}
    (hir : pf₁.inputRows = pf₂.inputRows) (hsib : pf₁.siblings = pf₂.siblings)
    (msg₀ : Compiled.Msg K D_dig P.batches) (r : TensorChal K W Mopen)
    (β : ℕ → K) (index : ℕ) (t : Fin P.queries) :
    ∀ i, P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
  have hop : P.opened pf₁ t = P.opened pf₂ t := by
    funext j k
    unfold Compiled.MultiParams.opened
    rw [hir]
  have hfold : ∀ i, P.foldedTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.foldedTensor W Mopen coord pf₂ msg₀ r β index t i := by
    intro i
    induction i with
    | zero => rw [P.foldedTensor_zero, P.foldedTensor_zero, hop]
    | succ i ih =>
      rw [P.foldedTensor_succ, P.foldedTensor_succ, hop]
      have hcr : P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
          P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
        unfold Compiled.MultiParams.commitRowTensor
        rw [ih, hsib]
      rw [hcr]
  intro i
  unfold Compiled.MultiParams.commitRowTensor
  rw [hfold i, hsib]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-batch input `Merkle.verifyOpenings` checks from multi-arity `P.verifyWithTensor`. -/
private theorem verifyWithTensor_multi_input_of_run {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ b : Fin P.batches,
      Merkle.verifyOpenings (hasherOf g) ((msg 0).inputRoots b) (P.dims b)
        (Array.ofFn fun t => idx t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hin := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h').1).1
  exact fun b => List.all_eq_true.mp hin b (List.mem_finRange b)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-round commit `Merkle.verifyOpenings` checks from multi-arity `P.verifyWithTensor`. -/
private theorem verifyWithTensor_multi_commit_of_run {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ i < P.rounds,
      Merkle.verifyOpenings (hasherOf g) (msg (i + 1)).commitRoot (P.commitDims i)
        (Array.ofFn fun t => idx t >>> P.cum (i + 1))
        (Array.ofFn fun t => #[P.encRow (P.commitRowTensor W Mopen coord pf (msg 0) rT β (idx t) t i)])
        (Array.ofFn (pf.commitPaths i)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hcom := ((Bool.and_eq_true _ _).mp h').2
  exact fun i hi => List.all_eq_true.mp hcom i (List.mem_range.mpr hi)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Multi-arity pinned message view at round `j`. -/
private noncomputable def pinnedMsgMulti
    (M : StarkModel F EF K) (sys : System F D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ζ z0 : EF) (pins : Array (Array EF)) (j : ℕ) :
    Compiled.Msg K D_dig (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length :=
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  viewMulti M.toFieldModel sys.fri shape arities
    (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
      (claimValues claims) pproof.openingProof j)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Per-round commit-path restoration list for multi-arity `modelParamsMulti` over an abstract
`shape`. -/
private noncomputable def comRestoreListMulti
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (msg0 : Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) :
    List (Option (Array (List D_dig))) :=
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let pf0 := modelProofMulti M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  List.map (fun i : ℕ =>
    (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
      (P.commitDims i)
      (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
      (Array.ofFn fun k : Fin P.queries =>
        #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities) pf0 msg0 rT
          βM (idxM k) k i)])
      (match pproof.openingProof.commitPhaseOpenings[i]? with
        | some o => o.openingProof | none => ⟨#[]⟩)).run g)
    (List.range P.rounds)

omit [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Compiled multi-arity tensor verifier execution over an abstract `shape`. -/
private noncomputable def verMultiRun
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) : Bool :=
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
    (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tensorCoordMulti sys.fri shape arities)
    (modelProofMulti M.toFieldModel sys.fri shape
      (pproof.withPaths inPaths comPaths).openingProof)
    msgM rT βM idxM).run g

omit [Field K] [DecidableEq K] [DecidableEq D_dig] [Inhabited D_dig]
  [DecidableEq F] [DecidableEq EF] in
private lemma withPaths_queryResultTensorMulti' (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (points values : Array EF)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (ch : TensorChallenges EF) (t : ℕ) :
    queryResultTensorMulti (F := F) params shape arities points values
        (pproof.withPaths inPaths comPaths).openingProof ch t =
      queryResultTensorMulti (F := F) params shape arities points values
        pproof.openingProof ch t := by
  have hqr : Fri.queryRows (pproof.withPaths inPaths comPaths).openingProof t =
      Fri.queryRows pproof.openingProof t := by
    unfold Fri.queryRows
    simp only [Proof.withPaths]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp [Array.getElem_map, Array.getElem_mapIdx]
  have hsib : (fun i => Fri.siblingsMulti (pproof.withPaths inPaths comPaths).openingProof i t) =
      (fun i => Fri.siblingsMulti pproof.openingProof i t) := by
    funext i
    unfold Fri.siblingsMulti
    simp only [Proof.withPaths, Array.getElem?_mapIdx]
    cases pproof.openingProof.commitPhaseOpenings[i]? <;> rfl
  unfold queryResultTensorMulti Fri.checkQueryTensorMulti
  rw [hqr, hsib]
  rfl

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `inputChecks` under multi-arity `modelParamsMulti` from `f₁` to `f₂`. -/
private theorem inputChecks_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (inL : List (Array (List D_dig)))
    (idxM : Fin (modelParamsMulti M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
      (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
      (scheduleOfShape_sum_le hcap)).queries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length)
    (hmsg0 : msgM 0 = viewMulti M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
      (messagesMulti sys.fri
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
        (claimValues (openingClaimsPinned sys pproof ζ z0 pins)) pproof.openingProof 0))
    (hidxM : ∀ k, idxM k = ch.indices.getD k.val 0)
    (hinPruned₁ : inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true)
    (hinArr : inL.toArray = inPaths)
    (hinM : (List.map (fun b : Fin (modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).batches =>
      (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).n -
            Merkle.maxLogHeight ((modelParamsMulti M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).dims b).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths #[] #[]).openingProof).inputRows b))
        (match pproof.openingProof.inputOpenings[b.val]? with
          | some o => o.openingProof | none => ⟨#[]⟩)).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂))
      (List.finRange _)).mapM id = some inL)
    (hverIn₂ : ∀ b : Fin (modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).batches,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) ((msgM 0).inputRoots b)
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).n -
            Merkle.maxLogHeight ((modelParamsMulti M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).dims b).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputRows b))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths b)) = true) :
    inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  obtain ⟨hinLen, hinGet⟩ := getElem_of_mapM_id_eq_some hinM
  refine Exec.CompletenessChecks.inputChecks_of_open
    (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂))) fun b hb => ?_
  have hbP : b < P.batches := hb
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hinPruned₁
  have hb1 := hinPruned₁ b hb
  split at hb1
  · next root o hroot ho =>
    obtain ⟨_, _, hver1⟩ := prunedMmcs_accepts hb1
    obtain ⟨hrowsSz, _⟩ := Exec.Checks.size_of_verifyOpenings hver1
    rw [Array.size_ofFn] at hrowsSz
    have ho' : pproof.openingProof.inputOpenings[b]? = some (o : BatchOpening F (PrunedPaths D_dig)) := ho
    have ho0 : (pproof.withPaths #[] #[]).openingProof.inputOpenings[b]? =
        some { openedValues := o.openedValues, openingProof := #[] } := by
      dsimp only [Proof.withPaths]; rw [Array.getElem?_mapIdx, ho']; rfl
    have hrowsEq : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel := by
      refine Array.ext (by simp [hrowsSz]) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, Array.getElem_map, modelProofMulti, queryRows]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho0, Option.map_some,
        Option.getD_some, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa [hrowsSz] using h1), Option.getD_some]
    have hidx_eq : (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList)) := by
      congr 1; funext k; rw [hidxM k]; rfl
    have hrest_b := hinGet b
      (by rw [List.length_map, List.length_finRange]; exact hbP)
      (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, run_restorePathsM,
      hhash₂, ho'] at hrest_b
    let paths := inL[b]'(by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    have hrest_in : restorePaths (inputHasher M.toFieldModel (hasherOf fFS₂))
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList))
        o.openedValues o.openingProof = some paths :=
      (restorePaths_map M.base.toModel (hasherOf fFS₂) _ _ _ _).trans
        (by rw [← hrowsEq, ← hidx_eq]; exact hrest_b)
    have hpaths_eq : inPaths.getD b #[] = paths := by
      rw [← hinArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.inputOpenings[b]? =
        some (BatchOpening.mk o.openedValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_b
      simpa using h1
    have hver_b : Merkle.verifyOpenings (hasherOf fFS₂) ((msgM 0).inputRoots ⟨b, hb⟩)
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩)) = true :=
      hverIn₂ ⟨b, hbP⟩
    have hroot_eq : (msgM 0).inputRoots ⟨b, hb⟩ = root := by
      rw [hmsg0]
      simp only [viewMulti, messagesMulti, ite_true, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hrowsEqU : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel := by
      refine Array.ext (by simp [hrowsSz]) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, Array.getElem_map, modelProofMulti, queryRows]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, hoU, Option.map_some,
        Option.getD_some, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa [hrowsSz] using h1), Option.getD_some]
    have hpathsEqU : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩) =
        paths := by
      refine Array.ext (by rw [Array.size_ofFn, hpathsSz]; rfl) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, modelProofMulti, hoU]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    rw [hroot_eq, hrowsEqU, hpathsEqU, hidx_eq] at hver_b
    refine ⟨root, o, hroot, ho, ?_⟩
    exact prunedMmcs_of_restore hrest_in
      ((Exec.Checks.verifyOpenings_inputHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_b)
  · exact absurd hb1 (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `commitChecksMulti` under multi-arity `modelParamsMulti` from `f₁` to `f₂`. -/
private theorem commitChecks_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity) (shape : ClaimShape)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (coms : Array D_dig) (pts vals : Array EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (comL : List (Array (List D_dig)))
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K)
    (idxM : Fin sys.fri.numQueries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (hmsgM : ∀ j, msgM j = viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
      (messagesMulti sys.fri (scheduleOfShape sys.fri shape) coms pts vals pproof.openingProof j))
    (hfs : Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri shape) sys.fri shape coms pts
      vals pproof.openingProof = true)
    (hag0 : AgreesTensorMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape) coms
      pts vals (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM)
    (hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensorMulti (F := F) sys.fri shape (scheduleOfShape sys.fri shape) pts vals
        (pproof.withPaths #[] #[]).openingProof ch k.val).ok = true)
    (hcomPruned₁ : commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (scheduleOfShape sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri shape (scheduleOfShape sys.fri shape) pts vals
          pproof.openingProof ch k.val).map (·.rows)) = true)
    (hcomArr : comL.toArray = comPaths)
    (hcomM : (comRestoreListMulti M sys hcap shape pproof htwo (msgM 0) rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂)).mapM id = some comL)
    (hverRun₂ : verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true) :
    commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (scheduleOfShape sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri shape (scheduleOfShape sys.fri shape) pts vals
          pproof.openingProof ch k.val).map (·.rows)) = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  have hfs0 : Fri.shapeOkMultiArity (F := F) arities sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof = true :=
    (withPaths_friShapeOkMultiArity _ sys.fri _ _ _ _ pproof #[] #[]).trans hfs
  unfold comRestoreListMulti at hcomM
  obtain ⟨hcomLen, hcomGet⟩ := getElem_of_mapM_id_eq_some hcomM
  unfold verMultiRun at hverRun₂
  have hverCom₂ := verifyWithTensor_multi_commit_of_run hverRun₂
  refine commitChecksMulti_of_open'
    (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) fun i hi => ?_
  have hiP : i < P.rounds := hi
  simp only [Fri.commitChecksMulti, List.all_eq_true, List.mem_range] at hcomPruned₁
  have hci := hcomPruned₁ i hi
  split at hci
  · next root o hroot ho =>
    let oP : CommitPhaseStep EF (PrunedPaths D_dig) := o
    have ho' : pproof.openingProof.commitPhaseOpenings[i]? = some oP := ho
    have ha_eq : arities.getD i 1 = P.logArity i := by
      dsimp only [P, modelParamsMulti, Compiled.MultiParams.logArity]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
    have hdims_eq : #[Dimensions.mk (2 ^ arities.getD i 1)
        (logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1))].map
          (scaleWidth M.leafWidth) = P.commitDims i := by
      rw [ha_eq]
      simp only [List.map_toArray, List.map_cons, List.map_nil, scaleWidth]
      rfl
    have hrowsEq :
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[(queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof ch
              k.val).rows.getD i #[]]).map
          (fun r => r.map fun row => Compiled.encRow M.leafEnc (row.map M.ext.toModel)) =
        Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
            (modelProofMulti M.toFieldModel sys.fri shape
              (pproof.withPaths #[] #[]).openingProof)
            (msgM 0) rT βM (idxM k) k i)] := by
      refine Array.ext (by simp; rfl) fun k h1 h2 => ?_
      have hk : k < P.queries := by rw [Array.size_map, Array.size_ofFn] at h1; exact h1
      simp only [Array.getElem_map, Array.getElem_ofFn]
      have hqr := rows_queryResultTensorMulti M.toFieldModel sys.fri shape arities
        (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap) hfs0 hag0 ⟨k, hk⟩ (hok_all ⟨k, hk⟩) hi
      rw [withPaths_queryResultTensorMulti'] at hqr
      have hmap1 : ∀ (x : Array EF),
          Array.map (fun row => Compiled.encRow M.leafEnc (Array.map M.ext.toModel row)) #[x] =
            #[Compiled.encRow M.leafEnc (Array.map M.ext.toModel x)] := fun x => by simp
      rw [hmap1]
      exact congrArg (fun x => #[Compiled.encRow M.leafEnc x]) hqr
    have hidx_eq : (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>> cumLogArity arities (i + 1)) := by
      congr 1; funext k; rw [hag0.index k]; rfl
    have hrest_i := hcomGet i
      (by rw [List.length_map, List.length_range]; exact hiP)
      (by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    simp only [List.getElem_map, List.getElem_range, run_restorePathsM, hhash₂, ho'] at hrest_i
    let paths := comL[i]'(by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    have hrest_com : restorePaths (friHasher M.toFieldModel (hasherOf fFS₂))
        #[⟨2 ^ arities.getD i 1,
          logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1)⟩]
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>> cumLogArity arities (i + 1))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[(queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof ch
              k.val).rows.getD i #[]])
        oP.openingProof = some paths :=
      (restorePaths_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _).trans
        (by rw [hdims_eq, ← hidx_eq, hrowsEq]; exact hrest_i)
    have hpaths_eq : comPaths.getD i #[] = paths := by
      rw [← hcomArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hcomLen, List.length_map, List.length_range]; exact hiP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.commitPhaseOpenings[i]? =
        some (CommitPhaseStep.mk oP.logArity oP.siblingValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_i
      simpa using h1
    have hver_i := hverCom₂ i hiP
    rw [hhash₂] at hver_i
    have hroot_eq : (msgM (i + 1)).commitRoot = root := by
      have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      have hle : i + 1 ≤ arities.length := hi
      rw [hmsgM (i + 1)]
      simp only [viewMulti, messagesMulti, hne0, ↓reduceIte, Nat.add_sub_cancel]
      rw [ite_eq_left hle]
      have hdig : digestsIn ((.digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then [] else
            [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) : RawMsg F EF D_dig) =
          [pproof.openingProof.commitPhaseCommits.getD i default] := by
        split_ifs <;> simp [digestsIn]
      rw [hdig]
      simp [Array.getD_eq_getD_getElem?, hroot]
    have hpathsEqU : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).commitPaths i) =
        paths := by
      refine Array.ext (by rw [Array.size_ofFn, hpathsSz]; rfl) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, modelProofMulti, hoU]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    have hrow_u : ∀ k : Fin P.queries,
        P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
          (modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof)
          (msgM 0) rT βM (idxM k) k i =
        P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
          (modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof)
          (msgM 0) rT βM (idxM k) k i := fun k => by
      refine commitRowTensor_congr_multi ?_ ?_ _ _ _ _ _ _
      · funext b t
        simp only [modelProofMulti, queryRows, Proof.withPaths]
        congr 2
        refine Array.ext (by simp) fun j h1 h2 => by simp [Array.getElem_map, Array.getElem_mapIdx]
      · funext j t
        simp only [modelProofMulti, siblingsMulti, Proof.withPaths, Array.getElem?_mapIdx]
        cases pproof.openingProof.commitPhaseOpenings[j]? <;> rfl
    have hrowsU_eq :
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
            (modelProofMulti M.toFieldModel sys.fri shape
              (pproof.withPaths inPaths comPaths).openingProof)
            (msgM 0) rT βM (idxM k) k i)]) =
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
            (modelProofMulti M.toFieldModel sys.fri shape
              (pproof.withPaths #[] #[]).openingProof)
            (msgM 0) rT βM (idxM k) k i)]) := by
      congr 1; funext k; rw [hrow_u k]
    have hver_i' := verifyOpenings_eq_true_of_eq (hasherOf fFS₂) hroot_eq hdims_eq.symm
      hidx_eq (hrowsU_eq.trans hrowsEq.symm) hpathsEqU hver_i
    refine ⟨root, oP, hroot, ho', ?_⟩
    have hrows_simp :
        (Array.ofFn (n := sys.fri.numQueries) fun t =>
          #[(((Array.ofFn fun k : Fin sys.fri.numQueries =>
              queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof
                ch k.val).map (·.rows)).getD t.val []).getD i #[]]) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[(queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof ch
              k.val).rows.getD i #[]]) := by
      congr 1; funext t; simp only [Exec.Checks.getD_map_ofFn]
    rw [hrows_simp]
    exact prunedMmcs_of_restore hrest_com
      ((Exec.Checks.verifyOpenings_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_i')
  · exact absurd hci (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: construct `AgreesTensorMulti` from `transcriptFromTensorMulti` and transcript answers
(multi-arity). -/
private theorem agreesTensorMulti_of_transcript_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig) (ms₁ : ℕ → RawMsg F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      arities (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2))),
      UAtTensor ms₁
        ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
          ((claimValues claims).toList.map .ext)) 5 (ms₁ 5) false 0 0 →
      0 < tensorNumChallenges W + tensorNumChallenges Mopen →
      (∀ i < arities.length,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) →
      ms₁ (5 + 1 + arities.length) =
        finalMessageMulti arities pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) →
      pproof.openingProof.finalPoly.size ≠ 0 →
      (∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j = Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j) →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM
        (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
        (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) := by
  intro fFS₁ shape arities P W Mopen claims ch msgM t ha5 hpos hmC hmF hfinal hans_t
  obtain ⟨hcol, hopen, hcolW, hopenW, hβ, _, hidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor fFS₁ M.toFieldModel sys.fri shape arities
      pproof.openingProof 5 ha5 hpos hmC hmF hfinal
  change ch.schedule.colChallenges = _ at hcol
  change ch.schedule.openChallenges = _ at hopen
  change ch.betas = _ at hβ
  change ch.indices = _ at hidx
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  refine
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => ?_
      openChals := fun b => ?_
      beta := fun i hi => ?_
      index := fun k => ?_ }
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
    have hg : ch.schedule.colChallenges[b.val]'hlt =
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt b.val) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt k))
        (tensorNumChallenges W) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
    have hg : ch.schedule.openChallenges[b.val]'hlt =
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + b.val)) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + k)))
        (tensorNumChallenges Mopen) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · have hi' : i < P.rounds := hi
    rw [ite_eq_left hi', tFieldAt, hans_t (6 + i) (by omega), hβ,
      Cryptix.CertiFRI.Exec.Transcript.getD_map_range, ite_eq_left hi, Function.surjInv_eq M.surj]
  · rw [hans_t (6 + P.rounds) (by omega), hidx, Cryptix.CertiFRI.Exec.Transcript.getD_map_range,
      ite_eq_left k.isLt]
    rfl

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: lift unpruned multi-arity `verifyClaimsFromTensorMultiArity` acceptance on `f₁` to
compiled `P.verifyWithTensor` acceptance on `projHashFun f₁`. -/
private theorem verRun_of_unprune_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig)
    (inPaths comPaths : Array (Array (List D_dig))) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      arities (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin P.queries → ℕ),
      claimShape claims = shape →
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM rT βM idxM →
      verifyClaimsFromTensorMultiArity (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
        (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri claims
        (pproof.withPaths inPaths comPaths).openingProof = true →
      (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
        (tensorCoordMulti sys.fri shape arities)
        (modelProofMulti M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof)
        msgM rT βM idxM).run (Cryptix.CertiFRI.Sponge.projHashFun f₁) = true := by
  intro fFS₁ shape arities P W Mopen claims ch msgM rT βM idxM hsh hfs hag0 hvUnp₁
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at hvUnp₁
  have hvtUnp₁ : verifyWithTensorMulti
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch = true := by
    have haux : ∀ sh, sh = shape →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
          (scheduleOfShape sys.fri sh)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof
          (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri
            sh (scheduleOfShape sys.fri sh) (claimValues claims)
            (pproof.withPaths inPaths comPaths).openingProof) = true →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof ch = true := by
      rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hvUnp₁.2.2
  have hfsU : Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof = true :=
    (withPaths_friShapeOkMultiArity _ sys.fri _ _ _ _ pproof inPaths comPaths).trans hfs
  have hagU : AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch msgM rT βM idxM :=
    { msg := fun j _ => congrArg (viewMulti M.toFieldModel sys.fri shape arities)
        (by cases j <;> rfl)
      colSize := hag0.colSize
      openSize := hag0.openSize
      colWeights := hag0.colWeights
      openWeights := hag0.openWeights
      colChals := hag0.colChals
      openChals := hag0.openChals
      beta := hag0.beta
      index := hag0.index }
  obtain ⟨_, hmc⟩ := modelChecksTensorMulti_of_verifyWithTensorMulti M.toFieldModel sys.fri
    shape arities (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap) (hasherOf fFS₁) hfsU hagU hvtUnp₁
  exact (P.run_verifyWithTensor W Mopen (tensorCoordMulti sys.fri shape arities)
    (Cryptix.CertiFRI.Sponge.projHashFun f₁) _ _ _ _ _).trans hmc

omit [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `verifyWithTensorMulti` across two pruned MMCS hasher pairs. -/
private theorem verifyWithTensorMulti_transfer
    (inH₁ inH₂ : MerkleHasher F D_dig) (friH₁ friH₂ : MerkleHasher EF D_dig)
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ) (commitments : Array D_dig)
    (points values : Array EF)
    (proof : FriProof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ch : TensorChallenges EF)
    (hvt₁ : verifyWithTensorMulti (prunedMmcs inH₁) (prunedMmcs friH₁) params shape arities
      commitments points values proof ch = true)
    (hin : inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices =
      true →
      inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices = true)
    (hcom : (∀ k : Fin params.numQueries,
        (queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).ok =
          true) →
      commitChecksMulti (prunedMmcs friH₁) params.numQueries (logMaxHeight params.logBlowup shape)
        arities proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows)) = true →
      commitChecksMulti (prunedMmcs friH₂) params.numQueries (logMaxHeight params.logBlowup shape)
        arities proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows)) = true) :
    verifyWithTensorMulti (prunedMmcs inH₂) (prunedMmcs friH₂) params shape arities commitments
      points values proof ch = true := by
  have hsplit : (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).all
          (·.ok)
      && commitChecksMulti (prunedMmcs friH₁) params.numQueries
        (logMaxHeight params.logBlowup shape) arities
        proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows))) = true := hvt₁
  simp only [Bool.and_eq_true] at hsplit
  obtain ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin₁⟩, hqOk⟩, hcom₁⟩ := hsplit
  have hok_all : ∀ k : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).ok =
        true := fun k => by
    have h := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    rwa [Array.getElem_ofFn] at h
  show (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).all
          (·.ok)
      && commitChecksMulti (prunedMmcs friH₂) params.numQueries
        (logMaxHeight params.logBlowup shape) arities
        proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows))) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin hin₁⟩, hqOk⟩, hcom hok_all hcom₁⟩

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer multi-arity `inputChecks` from `f₁` to `f₂` via `restorePinnedPathsMultiHashM`
and `P.verifyWithTensor`. -/
private theorem restore_hin_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgMulti M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      (∀ k, idxM k = ch.indices.getD k.val 0) →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true →
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) →
      verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true := by
  intro shape arities P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hidxM hinPruned₁ hrestRun₂ hverRun₂
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf (spongeToFS s₀ f₂) :=
    (hasherOf_spongeToFS s₀ f₂).symm
  rw [restorePinnedPathsMultiHashM, run_bind, run_bind] at hrestRun₂
  split at hrestRun₂
  · next inL _ hinM _ =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at hrestRun₂
    rw [run_mapM_oc] at hinM
    unfold verMultiRun at hverRun₂
    have hverIn₂ := verifyWithTensor_multi_input_of_run hverRun₂
    exact inputChecks_congr_multi s₀ M sys hcap pproof pins htwo ζ z0 ch inPaths comPaths inL
      idxM msgM rfl hidxM hinPruned₁ hrestRun₂.1 hinM (fun b => by rw [← hhash₂]; exact hverIn₂ b)
  · rw [run_pure] at hrestRun₂
    exact absurd hrestRun₂ (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract the per-round commit-path restoration list from `restorePinnedPathsMultiHashM`. -/
private theorem restorePinnedPathsMultiHashM_com
    (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width)
      (5 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2)))
    (ζ z0 : EF) (hζ_t : rep M (tFieldAt (chalsOf t) 4) = ζ)
    (hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x)
    (inPaths comPaths : Array (Array (List D_dig)))
    (h : (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run g =
      some (inPaths, comPaths)) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
    let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
    let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
    ∃ comL, comL.toArray = comPaths ∧
      (comRestoreListMulti M sys hcap shape pproof htwo (pinnedMsgMulti M sys pproof ζ z0 pins 0)
        rT βM idxM g).mapM id = some comL := by
  subst hζ_t; subst hz0_t
  rw [restorePinnedPathsMultiHashM, run_bind, run_bind] at h
  split at h
  · next _ comL _ hcomM =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [run_mapM_oc] at hcomM
    exact ⟨comL, h.2, hcomM⟩
  · rw [run_pure] at h
    exact absurd h (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer multi-arity `commitChecksMulti` from `f₁` to `f₂` via
`restorePinnedPathsMultiHashM` and `P.verifyWithTensor`. -/
private theorem restore_hcom_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgMulti M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      (∀ k : Fin sys.fri.numQueries,
        (queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
          (claimValues claims) pproof.openingProof ch k.val).ok = true) →
      commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) arities
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
            (claimValues claims) pproof.openingProof ch k.val).map (·.rows)) = true →
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) →
      verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) arities
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
            (claimValues claims) pproof.openingProof ch k.val).map (·.rows)) = true := by
  intro shape arities P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hζ_t hz0_t hfs hag0 hok hcomPruned₁ hrestRun₂ hverRun₂
  obtain ⟨comL, hcomArr, hcomM⟩ := restorePinnedPathsMultiHashM_com M sys hcap pproof pins htwo t
    ζ z0 hζ_t hz0_t (Cryptix.CertiFRI.Sponge.projHashFun f₂) inPaths comPaths hrestRun₂
  have f0 := commitChecks_congr_multi s₀ M sys hcap shape (f₁ := f₁) (f₂ := f₂) pproof htwo
    (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) ch inPaths comPaths comL
    rT βM idxM msgM
  have f1 := f0 (fun _ => rfl) hfs hag0
    (fun k => by rw [withPaths_queryResultTensorMulti']; exact hok k)
  exact f1 hcomPruned₁ hcomArr hcomM hverRun₂

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer multi-arity `verifyWithTensorMulti` from `f₁` to `f₂` given matching restored
paths and compiled verifier acceptance on `f₂`. -/
private theorem verifyWithTensorMulti_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgMulti M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁)))) sys.fri
        shape arities (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true →
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) →
      verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂)))) sys.fri
        shape arities (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true :=
  fun t inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁ hrestRun₂ hverRun₂ =>
    verifyWithTensorMulti_transfer _ _ _ _ sys.fri _ _ _ _ _ _ ch hvt₁
      (fun hin₁ => restore_hin_congr_multi s₀ M sys hcap pproof pins htwo ζ z0 ch t inPaths
        comPaths (fun k => hag0.index k) hin₁ hrestRun₂ hverRun₂)
      (fun hok hcom₁ => restore_hcom_congr_multi s₀ M sys hcap pproof pins htwo ζ z0 ch t inPaths
        comPaths hζ_t hz0_t hfs hag0 hok hcom₁ hrestRun₂ hverRun₂)

/-- Helper: multi-arity `checkAfterChallengesPinned` congruence from `shardCompPinnedMultiSponge`
outcome. -/
private theorem checkAfterChallengesPinned_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (hcap : 0 < sys.fri.maxLogArity) (hfixed : sys.FixedOk)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hf₁ : ∀ x y, l₁.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l₁.dlookup x = some y → f₂ x = y)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hz0 : z0 = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor
      (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA (spongeToFS s₀ f₁)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
      s 3 (.ext γ :: mid) false 0 0)
    (hcheck₁ : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (uChallengerTensor (spongeToFS s₀ f₁) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    (∀ j < 5,
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j =
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₂)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₂)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j) ∧
    checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (uChallengerTensor (spongeToFS s₀ f₂) M.toFieldModel) sys pproof s β γ acc z0 pins = true := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) true
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
  obtain ⟨htwo, inPaths, comPaths, hrestRun₁, hcheckUnp₁⟩ :=
    unprune_checkPinnedMulti M sys hcap hfixed fFS₁ pproof m0 pm mid pins hshape hpins β γ acc z0
      s hz0 hγ hs hcheck₁
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  set rMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  unfold shardCompPinnedMultiSponge at hout
  rw [dite_eq_left hcap, dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f₁ hder hf₁
      (fun j _ => digestsIn_nextMsgPinned_le true M sys B _ m0 pm mid pins hm0 hpm hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hf₁' : ∀ x y, l'.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₂' : ∀ x y, l'.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₁'' : ∀ x y, l''.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h hver.prefix)
    have hf₂'' : ∀ x y, l''.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h hver.prefix)
    obtain ⟨_, _, htl₁, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₁ hder hf₁' hr_le
    obtain ⟨_, _, htl₂, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₂ hder hf₂' hr_le
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hf₁''
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge, htl₁, hrestRun₁ _ (hasherOf_spongeToFS s₀ f₁).symm] at h1
      exact h1.symm
    subst hoptEq
    dsimp only at hver
    obtain ⟨_, hans_eq, hans_ms1⟩ := answer_congr_of_fsTranscript_eq next htl₁ htl₂
    refine ⟨fun j hj => hans_eq j (by omega), ?_⟩
    obtain ⟨hmc_eq, hζ_val, ha5⟩ := mainChallenges_congr_pinned true s₀ M sys pproof m0 pm mid
      pins hshape γ z0 s hz0 hγ hs (fun j hj => hans_ms1 j (by omega))
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, ↓reduceIte] at hcheck₁ hcheckUnp₁ ⊢
    change (((zetaOk pproof (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true ∧
          pinningPointOk sys.fri.logBlowup pproof z0 = true) ∧
        tensorCapOk sys.fri (claimShape (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)) = true) ∧
      verifyClaimsFromTensorMultiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel)
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).state sys.fri
        (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)
        pproof.openingProof = true) ∧
      constraintsOk sys pproof β γ acc
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).alpha
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true
    rw [← hmc_eq]
    set mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) s pproof
    set claims := openingClaimsPinned sys pproof mc.zeta z0 pins
    obtain ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, hv₁⟩, hconstr⟩ := hcheck₁
    refine ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, ?_⟩, hconstr⟩
    have hsh : claimShape claims = shape := by
      rw [claimShape_openingClaimsPinned sys pproof hshape hfixed mc.zeta z0 pins hpins,
        ← M.degree_eq]
    have hact_ne : ¬ (activeIndices pproof.active).isEmpty := by
      have h := hshape
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
    have hpos : 0 < tensorNumChallenges W + tensorNumChallenges Mopen :=
      pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne pproof.logDegrees
    simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
      verifyFromTensorWithSchedule, Bool.and_eq_true] at hv₁ ⊢
    obtain ⟨hwu, hfs_c, hvt₁⟩ := hv₁
    refine ⟨hwu, hfs_c, ?_⟩
    have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true := by
      have h : Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri (claimShape claims)) sys.fri
          (claimShape claims) (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          pproof.openingProof = true := hfs_c
      exact (show ∀ sh, sh = shape →
        Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri sh) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          pproof.openingProof = true → _ by rintro _ rfl h'; exact h') (claimShape claims) hsh h
    have hfinal : pproof.openingProof.finalPoly.size ≠ 0 := by
      have h := hfs
      simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.2]
      exact (Nat.two_pow_pos _).ne'
    have hmC : ∀ i < arities.length,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
      rw [show 5 + 1 + i = i + 6 by omega]
      show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
      rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
        Nat.add_sub_cancel]
      rfl
    have hmF : ms₁ (5 + 1 + arities.length) =
        finalMessageMulti arities pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
      rw [show 5 + 1 + arities.length = arities.length + 6 by omega]
      show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
        (arities.length + 1) = _
      rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
      rfl
    have hPr : P.rounds = arities.length := rfl
    have htail_eq :
        transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          arities (claimValues claims) pproof.openingProof =
        transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri shape
          arities (claimValues claims) pproof.openingProof :=
      uChallengerTensor_transcriptTailMulti_congr M.toFieldModel sys.fri shape arities
        pproof.openingProof 5 ha5 hpos hmC hmF hfinal (fun j hj => hans_ms1 (5 + j) (by rw [hPr]; omega))
    have hans_t : ∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j := fun j hj => by
      rw [htl₁]; exact tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next hj
    have hag0 := agreesTensorMulti_of_transcript_multi s₀ M sys hcap f₁ pproof pins htwo mc.zeta
      z0 mc.state ms₁ t ha5 hpos hmC hmF hfinal hans_t
    have hζ_t : rep M (tFieldAt (chalsOf t) 4) = mc.zeta := by
      show rep M (tAnsAt (chalsOf t) 4).field = _
      rw [hans_t 4 (by omega), hζ_val]
    have hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0 := by
      show rep M (tAnsAt (chalsOf t) 0).field = _
      rw [hans_t 0 (by omega), hz0]; rfl
    have hrestRun₂ : (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) := by
      have h := hrestOut.run_eq hf₂''
      rwa [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h
    have hverRun₁ := verRun_of_unprune_multi s₀ M sys hcap f₁ pproof pins htwo mc.zeta z0 mc.state
      inPaths comPaths _ _ _ hsh hfs hag0 hcheckUnp₁.1.2
    have hverRun₂ :
        verMultiRun M sys hcap shape pproof htwo inPaths comPaths
          (pinnedMsgMulti M sys pproof mc.zeta z0 pins)
          (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
          (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
          (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)
          (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true := by
      unfold verMultiRun pinnedMsgMulti
      have h1 := hver.run_eq hf₁
      have h2 := hver.run_eq hf₂
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h1 h2
      have hmsg_eq : (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities
            ((openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins).map
              (·.commitment))
            (claimPoints (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (claimValues (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (pproof.withPaths inPaths comPaths).openingProof j)) =
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) pproof.openingProof j)) := by
        funext j; rw [hζ_t, hz0_t]; rfl
      rw [hmsg_eq] at h1 h2
      have hb : b = true := Eq.trans h1.symm hverRun₁
      exact Eq.trans h2 hb
    have hvt₁' : verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
        (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          arities (claimValues claims) pproof.openingProof) = true := by
      exact (show ∀ sh, sh = shape →
          verifyWithTensorMulti
            (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
            (scheduleOfShape sys.fri sh)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri sh
              (scheduleOfShape sys.fri sh) (claimValues claims) pproof.openingProof) = true →
          verifyWithTensorMulti
            (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
              arities (claimValues claims) pproof.openingProof) = true by
        rintro _ rfl h; exact h) (claimShape claims) hsh hvt₁
    have hvt₂ := verifyWithTensorMulti_congr_multi s₀ M sys hcap pproof pins htwo mc.zeta z0 _ t
      inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁' hrestRun₂ hverRun₂
    suffices ∀ (sh : ClaimShape), sh = shape →
        verifyWithTensorMulti (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri sh
          (scheduleOfShape sys.fri sh)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
          (transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri sh
            (scheduleOfShape sys.fri sh) (claimValues claims) pproof.openingProof) = true from
      this (claimShape claims) hsh
    rintro sh rfl
    rw [← htail_eq]
    exact hvt₂

/-! ### Verifier Computation `batchComp` & Combined Acceptance Congruence -/

/-- Concrete verifier query computation for a pinned batch attempt `a`. -/
noncomputable def batchComp (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (a : PAttemptPruned F EF D_dig) :
    OracleComp (STAnsSponge F EF D_dig K fslots slots width) Bool :=
  shardsCompPinnedSponge s₀ M sys B multiArity
    (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
    (a.batch.proofs.toList.take B.shards) 0

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompPinnedSponge' (s₀ : D_dig) (M : StarkModel F EF K)
    (sys : System F D_dig) (B : Bounds) (multiArity : Bool) (m0 pm : RawMsg F EF D_dig)
    (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))) (i : ℕ) :
    (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B multiArity m0 pm pinned proofs i).QueryBound
      (proofs.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B multiArity m0 pm pinned (pproof :: rest) i).QueryBound
        (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm _ _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
/-- Query bound of `batchComp`: at most `B.shards * shardQueriesPinnedSponge sys B twoAdicity`. -/
theorem queryBound_batchComp (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (B : Bounds) (multiArity : Bool) (a : PAttemptPruned F EF D_dig) :
    (batchComp (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B multiArity a).QueryBound
      (B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  (queryBound_shardsCompPinnedSponge' s₀ M sys B multiArity _ _ _ _ 0).mono
    (Nat.mul_le_mul_right _ (List.length_take_le _ _))

/-- **Query-completeness congruence of `batchPinnedPrunedSpongeAccepts`** (both binary and
multi-arity): if `batchComp` ran to an outcome log `l` on which two oracles `f₁` and `f₂` agree,
then acceptance of a covered attempt `a` under `f₁` implies acceptance under `f₂`. -/
theorem batchPinnedPrunedSpongeAccepts_congr_of_outcome
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {a : PAttemptPruned F EF D_dig}
    {l₀ l : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (batchComp s₀ M sys B multiArity a) l₀ b l)
    (hf₁ : ∀ x y, l.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l.dlookup x = some y → f₂ x = y)
    (hcov : BatchCoveredPinned sys B a)
    (hacc₁ : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f₁ a = true) :
    batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f₂ a = true := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set chal₁ := uChallengerTensor fFS₁ M.toFieldModel
  set chal₂ := uChallengerTensor fFS₂ M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc₁
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) chal₁ sys
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal₁.sampleExt (chal₁.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hm0 : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 hdr0 hh0
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 hdr0 proof0 hh0 hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsOk (Array.mem_of_getElem? hh0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsOk
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hi_pin : i < a.pinned.size := by rw [hpsz]; exact hi
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_pin, Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  -- Helper: per-shard `checkAfterChallengesPinned` congruence + first 5 answers equality.
  have hshard_step : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      (∀ j < 5,
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₁
          (fun j => nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
            (a.pinned.getD i #[]) j
            (fsTranscriptA fFS₁
              (nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
                (a.pinned.getD i #[])) j)) j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₂
          (fun j => nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
            (a.pinned.getD i #[]) j
            (fsTranscriptA fFS₂
              (nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
                (a.pinned.getD i #[])) j)) j) ∧
      checkAfterChallengesPinned multiArity
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) chal₂ sys proof
        (chal₁.observe
          (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).2.2 (observeNat i))
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (claimsAccumulator
          (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).1
          (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).2.1 hdr.claims).2
        (chal₁.sampleExt (chal₁.observeAll UStateTensor.init m0)).1
        (a.pinned.getD i #[]) = true := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    have hf₁' : ∀ x y, l₁.dlookup x = some y → f₁ x = y := fun x y h => hf₁ x y (dlookup_of_prefix h hl₁)
    have hf₂' : ∀ x y, l₁.dlookup x = some y → f₂ x = y := fun x y h => hf₂ x y (dlookup_of_prefix h hl₁)
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
    obtain ⟨hz, _, hγ, hs⟩ := pinnedChallenges_ufree M fFS₁ m0 pm (ms := ms₁) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS₁ next 1]; rfl)
    have hs' := hs.observe fFS₁ M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, _⟩, _⟩, _, hcheck⟩ := h
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    cases multiArity with
    | false =>
      exact checkAfterChallengesPinned_congr_bin s₀ M sys B hfixed proof m0 pm [observeNat i]
        (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩)
        hcomp hf₁' hf₂' hshape hpinsP _ _ _ _ _ hz hγ hs' hcheck
    | true =>
      exact checkAfterChallengesPinned_congr_multi s₀ M sys B (hcap rfl) hfixed proof m0 pm
        [observeNat i] (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩)
        hcomp hf₁' hf₂' hshape hpinsP _ _ _ _ _ hz hγ hs' hcheck
  -- From shard 0, prove `(z0, β, γ, s)` for `chal₁` and `chal₂` are identical!
  have hans0 := (hshard_step 0 hdr0 proof0 hh0 hproof0).1
  set next0 := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
    (proof0.withPaths #[] #[]) m0 pm [observeNat 0] (a.pinned.getD 0 #[])
  set ms₁₀ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
  set ms₂₀ := fun j => next0 j (fsTranscriptA fFS₂ next0 j)
  obtain ⟨hz₁, hβ₁, hγ₁, _⟩ := pinnedChallenges_ufree M fFS₁ m0 pm (ms := ms₁₀) rfl rfl hpm
    (by
      show [Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next0 2)))] = _
      rw [tLastField_fsTranscriptA_S fFS₁ next0 1]; rfl)
  obtain ⟨hz₂, hβ₂, hγ₂, _⟩ := pinnedChallenges_ufree M fFS₂ m0 pm (ms := ms₂₀) rfl rfl hpm
    (by
      show [Observation.ext (rep M (tLastField (fsTranscriptA fFS₂ next0 2)))] = _
      rw [tLastField_fsTranscriptA_S fFS₂ next0 1]; rfl)
  have hz_eq : (chal₁.sampleExt (chal₁.observeAll UStateTensor.init m0)).1 =
      (chal₂.sampleExt (chal₂.observeAll UStateTensor.init m0)).1 := by
    rw [hz₁, hz₂, hans0 0 (by omega)]
  have hβ_eq : (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
        UStateTensor.init m0)).2 pm)).1 =
      (lookupChallenges chal₂ (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
        UStateTensor.init m0)).2 pm)).1 := by
    rw [hβ₁, hβ₂, hans0 1 (by omega)]
  have hγ_eq : (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
        UStateTensor.init m0)).2 pm)).2.1 =
      (lookupChallenges chal₂ (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
        UStateTensor.init m0)).2 pm)).2.1 := by
    rw [hγ₁, hγ₂, hans0 2 (by omega)]
  have hst_eq : (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
        UStateTensor.init m0)).2 pm)).2.2 =
      (lookupChallenges chal₂ (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
        UStateTensor.init m0)).2 pm)).2.2 := by
    have hβ_eq' : (chal₁.sampleExt (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).1 =
        (chal₂.sampleExt (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
          UStateTensor.init m0)).2 pm)).1 := hβ_eq
    have hγ_eq' : (chal₁.sampleExt (chal₁.observe
          (chal₁.sampleExt (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).2
          (.ext (chal₁.sampleExt (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).1))).1 =
        (chal₂.sampleExt (chal₂.observe
          (chal₂.sampleExt (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
            UStateTensor.init m0)).2 pm)).2
          (.ext (chal₂.sampleExt (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
            UStateTensor.init m0)).2 pm)).1))).1 := hγ_eq
    -- In `uChallengerTensor`, `observe`, `observeAll`, and `(sampleExt s).2` do not depend on `f`.
    have hobs_indep : ∀ s o, chal₁.observe s o = chal₂.observe s o := fun _ _ => rfl
    have hobsAll_indep : ∀ s os, chal₁.observeAll s os = chal₂.observeAll s os := fun _ _ => rfl
    have hse2_indep : ∀ s, (chal₁.sampleExt s).2 = (chal₂.sampleExt s).2 := fun _ => rfl
    unfold lookupChallenges
    dsimp only
    rw [hobs_indep, hγ_eq', hse2_indep, hobs_indep, hβ_eq', hse2_indep, hobsAll_indep, hse2_indep,
      hobsAll_indep]
  -- Now reassemble `batchPinnedPrunedSpongeAccepts` for `f₂`!
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨?_, ?_⟩, ?_⟩
  · rwa [← hβ_eq, ← hγ_eq]
  · rintro ⟨⟨hdr, proof⟩, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList] at hmem
    obtain ⟨hh, hp⟩ := hmem
    have h1 := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, _⟩ := h1
    refine ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, ?_, ?_⟩
    · rwa [← hβ_eq, ← hγ_eq]
    · rw [← hst_eq, ← hβ_eq, ← hγ_eq, ← hz_eq]
      change checkAfterChallengesPinned multiArity
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) chal₂ sys proof
        (chal₁.observe _ (observeNat i)) _ _ _ _ _ = true
      exact (hshard_step i hdr proof hh hp).2
  · rwa [← hβ_eq, ← hγ_eq]

end AcceptCongrMulti

end Cryptix.CertiFRI.Qrom
