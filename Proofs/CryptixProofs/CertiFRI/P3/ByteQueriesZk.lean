import CryptixProofs.CertiFRI.P3.ByteQueries
import CryptixProofs.CertiFRI.Exec.Stark.HidingModel
import Cryptix.CertiFRI.P3.VerifyBytesZk

/-!
# Query bounds of the Merkle checks of the hiding byte-level verifier

The salted pruned scheme `hidingMmcs (prunedMmcs H)` checks one opening with the pruned scheme
over the matrices followed by one salt matrix per height group, a tree of the same height
(`maxLogHeight_dimsZk`). So it hashes at most as often as the pruned scheme on the matrices alone
(`qc_hidingVerify`), and the FRI checks of the hiding verifier stay within the bounds of
`P3/ByteQueries.lean` (`qc_verifyWithTensorMultiZ`).

The leaves are hashed through keyed BLAKE3 on the bytes `enc row` of a row (`hasherFromB`):
`saltedEntriesBytes` for the inputs (`zkBaseHasherOf_eq`), `saltedExt3EntriesBytes` for the
folding rounds (`zkExt3HasherOf_eq`).
-/

namespace Cryptix.CertiFRI.P3.ByteQueries

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Encoding ByteOracle Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark

/-! ## Leaves hashed on their bytes -/

section MerkleB

variable (sep : DomainSep) {T : Type} (enc : Array T → ByteArray)

/-- The byte-level query of a Merkle query whose leaves are hashed on the bytes `enc row`. -/
def merkleQueryB : FSQuery PUnit (fun _ => PUnit) (HashQuery T Digest) → DomainSep.KeyedInput
  | .chal _ _ => (HashCall.transcript ByteArray.empty).input sep
  | .other (.rows xs) => sep.leafInput (enc xs)
  | .other (.node a b) => (HashCall.node a b).input sep

/-- The answer of a Merkle query read from the byte-level answer. -/
def merkleAnswerB : ∀ x : FSQuery PUnit (fun _ => PUnit) (HashQuery T Digest),
    ByteAns (merkleQueryB sep enc x) → MAns T x
  | .chal _ _, _ => PUnit.unit
  | .other (.rows _), d => d
  | .other (.node _ _), d => d

/-- The hasher of rows hashed on the bytes `enc row`, with keyed BLAKE3 answered by `G`. -/
def hasherFromB (G : DomainSep.KeyedInput → Digest) : MerkleHasher T Digest where
  hashRows xs := G (sep.leafInput (enc xs))
  compress a b := G ((HashCall.node a b).input sep)

theorem hasherOf_merkleAnswerB (G : DomainSep.KeyedInput → Digest) :
    hasherOf (fun x => merkleAnswerB sep enc x (G (merkleQueryB sep enc x))) =
      hasherFromB sep enc G := rfl

theorem zkBaseHasherOf_eq (G : DomainSep.KeyedInput → Digest) :
    zkBaseHasherOf sep G = hasherFromB sep saltedEntriesBytes G := rfl

theorem zkExt3HasherOf_eq (G : DomainSep.KeyedInput → Digest) :
    zkExt3HasherOf sep G = hasherFromB sep saltedExt3EntriesBytes G := rfl

theorem qc_restorePathsB (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (proof : PrunedPaths Digest) :
    BQC (fun G => restorePaths (hasherFromB sep enc G) dims indices rows proof)
      (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)) :=
  QueryComputable.of_mapQueries (merkleQueryB sep enc) (merkleAnswerB sep enc)
    (Exec.Stark.queryBound_restorePathsM dims indices rows proof) fun G => by
      rw [Exec.Stark.run_restorePathsM, hasherOf_merkleAnswerB]

theorem qc_verifyOpeningsB (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (paths : Array (List Digest)) :
    BQC (fun G => Merkle.verifyOpenings (hasherFromB sep enc G) root dims indices rows paths)
      (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)) :=
  QueryComputable.of_mapQueries (merkleQueryB sep enc) (merkleAnswerB sep enc)
    (queryBound_verifyOpeningsM root dims indices rows paths) fun G => by
      rw [run_verifyOpeningsM, hasherOf_merkleAnswerB]

theorem qc_prunedVerifyB (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (proof : PrunedPaths Digest) :
    BQC (fun G => (prunedMmcs (hasherFromB sep enc G)).verifyMultiBatch root dims indices rows
        proof)
      (2 * (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))) :=
  QueryComputable.bind' (qc_restorePathsB sep enc dims indices rows proof)
    (m := indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))
    (W := fun o G => match o with
      | some paths => Merkle.verifyOpenings (hasherFromB sep enc G) root dims indices rows paths
      | none => false)
    (fun o => by
      rcases o with _ | paths
      · exact ((QueryComputable.const false).congr fun _ => rfl).mono (Nat.zero_le _)
      · exact qc_verifyOpeningsB sep enc root dims indices rows paths)
    (fun G => by
      rcases h : restorePaths (hasherFromB sep enc G) dims indices rows proof with _ | p <;>
        simp [prunedMmcs, h])
    (by omega)

/-- **The salted pruned scheme hashes at most as often as the pruned scheme on the matrices.** -/
theorem qc_hidingVerify {S : Type} (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    {U : Type} (rows : Array (Array (Array U))) (proof : HidingMultiProof S (PrunedPaths Digest))
    (enc' : Array (U ⊕ S) → ByteArray) :
    BQC (fun G => (hidingMmcs (prunedMmcs (hasherFromB sep enc' G))).verifyMultiBatch root dims
        indices rows proof)
      (2 * (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))) := by
  have key : ∀ (pre : Bool) (o : Option (List (Array (Array (U ⊕ S))))),
      BQC (fun G => pre && match o with
        | some ext => (prunedMmcs (hasherFromB sep enc' G)).verifyMultiBatch root
            (dims ++ ((saltGroups dims.toList).map fun h =>
              ({ width := 1, logHeight := h } : Dimensions)).toArray) indices ext.toArray
            proof.pruned
        | none => false)
      (2 * (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))) := by
    intro pre o
    rcases o with _ | ext
    · exact ((QueryComputable.const false).congr fun G => by simp).mono (Nat.zero_le _)
    · have h := (QueryComputable.const pre).and
        (qc_prunedVerifyB sep enc' root (dimsZk 1 dims) indices ext.toArray proof.pruned)
      rw [maxLogHeight_dimsZk 1] at h
      exact (h.congr fun G => rfl).mono (by omega)
  unfold hidingMmcs
  dsimp only
  obtain ⟨o, ho⟩ : ∃ o, @List.mapM Option instMonadOption (ℕ × Array (Array U))
      (Array (Array (U ⊕ S))) (fun x => Option.map (fun salts => Array.map (fun x => Array.map Sum.inl x) x.2 ++ salts.toArray)
        (saltRowsAt dims.toList proof.salts indices x.1)) (indices.toList.zip rows.toList) = o := ⟨_, rfl⟩
  refine (key (((rows.size == indices.size && rows.all fun x => x.size == dims.size) &&
      proof.salts.size == if indices.isEmpty = true then 0 else (saltGroups dims.toList).length) &&
      (saltGroups dims.toList).zipIdx.all fun x =>
        (proof.salts.getD x.2 #[]).size ==
          (saltNodes (Merkle.maxLogHeight dims.toList - x.1) indices).length) o).congr
    fun G => Eq.symm ?h
  case h =>
    erw [ho]
    cases o <;> rfl

end MerkleB

/-! ## The FRI checks of the hiding verifier -/

section Fri

variable (sep : DomainSep)

/-- `Fri.inputChecks` with the check of one batch given as a function `V` on proofs of type
`Pf`. -/
def inputChecksWithP {Pf : Type}
    (V : Digest → Array Dimensions → Array ℕ → Array (Array (Array Goldilocks)) → Pf → Bool)
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks Pf)) (indices : Array ℕ) : Bool :=
  (List.range shape.length).all fun b =>
    match commitments[b]?, inputOpenings[b]? with
    | some root, some opening =>
      V root (batchDims params.logBlowup (shape.getD b []))
        (Array.ofFn (n := params.numQueries) fun t =>
          indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
            Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList))
        opening.openedValues opening.openingProof
    | _, _ => false

theorem inputChecks_eqZ (G : DomainSep.KeyedInput → Digest) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks HidingPaths)) (indices : Array ℕ) :
    inputChecks (zkInputMmcsOf sep G) params shape commitments inputOpenings indices =
      inputChecksWithP (Pf := HidingPaths) (zkInputMmcsOf sep G).verifyMultiBatch params shape
        commitments inputOpenings indices := by
  unfold inputChecks inputChecksWithP
  dsimp only
  congr 1
  funext b
  rcases commitments[b]? with _ | root
  · rfl
  by_cases hb : b < inputOpenings.size
  · rw [Array.getElem?_eq_getElem hb]; erw [Array.getElem?_eq_getElem hb]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hb)]
    erw [Array.getElem?_eq_none (Nat.le_of_not_lt hb)]

/-- `Fri.commitChecksMulti` with the check of one round given as a function `V` on proofs of type
`Pf`. -/
def commitChecksMultiWithP {Pf : Type}
    (V : Digest → Array Dimensions → Array ℕ → Array (Array (Array GoldilocksExt3)) → Pf → Bool)
    (numQueries n : ℕ) (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 Pf)) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) : Bool :=
  (List.range arities.length).all fun i =>
    match commits[i]?, openings[i]? with
    | some root, some opening =>
      V root #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
        (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> cumLogArity arities (i + 1))
        (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
        opening.openingProof
    | _, _ => false

theorem commitChecksMulti_eqZ (G : DomainSep.KeyedInput → Digest) (numQueries n : ℕ)
    (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 HidingPaths)) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) :
    commitChecksMulti (zkFriMmcsOf sep G) numQueries n arities commits openings indices rows =
      commitChecksMultiWithP (Pf := HidingPaths) (zkFriMmcsOf sep G).verifyMultiBatch numQueries n
        arities commits openings indices rows := by
  unfold commitChecksMulti commitChecksMultiWithP
  dsimp only
  congr 1
  funext i
  rcases commits[i]? with _ | root
  · rfl
  by_cases hi : i < openings.size
  · rw [Array.getElem?_eq_getElem hi]; erw [Array.getElem?_eq_getElem hi]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    erw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem qc_inputChecksZ (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks HidingPaths)) (indices : Array ℕ) :
    BQC (fun G => inputChecks (zkInputMmcsOf sep G) params shape commitments inputOpenings
        indices)
      (shape.length * (2 * (params.numQueries * (3 * logMaxHeight params.logBlowup shape + 1)))) := by
  refine QueryComputable.congr ?_ fun G => (inputChecks_eqZ sep G params shape commitments
    inputOpenings indices).symm
  unfold inputChecksWithP
  refine (QueryComputable.listAll (Y := ByteAns) (m := 2 * (params.numQueries *
      (3 * logMaxHeight params.logBlowup shape + 1))) _ (List.range shape.length)
    (fun b _ => ?_)).mono (by rw [List.length_range])
  rcases commitments[b]? with _ | root
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  rcases inputOpenings[b]? with _ | opening
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  refine (qc_hidingVerify sep root _ _ opening.openedValues opening.openingProof
    saltedEntriesBytes).mono ?_
  rw [Array.size_ofFn]
  have := Exec.maxLogHeight_batchDims_le (lb := params.logBlowup) (shape := shape) b
  gcongr

theorem qc_commitChecksMultiZ (numQueries n : ℕ) (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 HidingPaths)) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) :
    BQC (fun G => commitChecksMulti (zkFriMmcsOf sep G) numQueries n arities commits openings
        indices rows)
      (arities.length * (2 * (numQueries * (3 * n + 1)))) := by
  refine QueryComputable.congr ?_ fun G => (commitChecksMulti_eqZ sep G numQueries n arities
    commits openings indices rows).symm
  unfold commitChecksMultiWithP
  refine (QueryComputable.listAll (Y := ByteAns) (m := 2 * (numQueries * (3 * n + 1))) _
    (List.range arities.length) (fun i _ => ?_)).mono (by rw [List.length_range])
  rcases commits[i]? with _ | root
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  rcases openings[i]? with _ | opening
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  refine (qc_hidingVerify sep root _ _ _ opening.openingProof saltedExt3EntriesBytes).mono ?_
  rw [Array.size_ofFn, maxLogHeight_toList_singleton]
  gcongr
  dsimp only
  omega

theorem qc_verifyWithTensorMultiZ (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths)
    (ch : TensorChallenges GoldilocksExt3) :
    BQC (fun G => verifyWithTensorMulti (zkInputMmcsOf sep G) (zkFriMmcsOf sep G) params shape
        arities commitments points values proof ch)
      (merkleQueries shape.length arities.length params.numQueries
        (logMaxHeight params.logBlowup shape)) := by
  have h2 := qc_commitChecksMultiZ sep params.numQueries
    (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
    proof.commitPhaseOpenings ch.indices
    ((Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params shape arities
        (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
          levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
            (cumLogArity arities r.val)).getD r []) points values proof ch t.val
        (ch.indices.getD t.val 0)).map (·.rows))
  have h1 := qc_inputChecksZ sep params shape commitments proof.inputOpenings ch.indices
  have := QueryComputable.and4 (ch.powOk && ch.indices.size == params.numQueries
    && (List.range params.numQueries).all
      (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)))
    ((Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params shape arities
        (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
          levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
            (cumLogArity arities r.val)).getD r []) points values proof ch t.val
        (ch.indices.getD t.val 0)).all (·.ok)) h1 h2
  refine (this.congr fun G => ?_).mono ?_
  · rfl
  · unfold merkleQueries; rw [Nat.add_mul]

end Fri

end Cryptix.CertiFRI.P3.ByteQueries
