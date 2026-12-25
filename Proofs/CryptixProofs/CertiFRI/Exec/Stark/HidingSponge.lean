import CryptixProofs.CertiFRI.Exec.Stark.HidingModel
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge

/-!
# The ideal hiding verifiers and their soundness experiments

The hiding verifiers of `Cryptix/CertiFRI/Stark/VerifierZk.lean` are generic in the two commitment
schemes. Their executable instantiation salts every Merkle leaf (`hidingMmcs (prunedMmcs H)`,
both for the input batches and for the folding rounds, as `multi-stark`'s `v6-zk` configuration
does). In the ideal model the leaves are hashed by the oracle on rows of `K`: a salt of type `S` is
read in `K` as `sw` values by a map `ι : S → Vector K sw`, and a salted leaf is hashed as the
row of its values in `K` followed by the values of its salt.

* For an input batch, a leaf holds base-field rows: `inputHasherZk m ι H` hashes
  `xs.flatMap (Sum.elim (fun a => #[m.base.toModel a]) (fun s => (ι s).toArray))`.
* For a folding round, a leaf holds one row of extension-field values. As in `friHasher`, every
  value is hashed as its base coordinates (the `ExtensionMmcs` flattening) and the salt follows:
  `friHasherZk m ι H` hashes `xs.flatMap (Sum.elim (coords in K) (fun s => (ι s).toArray))`. At the byte
  level this is the leaf `ext3RowBytes row ++ salt` (`DomainSep.saltedExt3RowBytes`), as the
  base-field leaf is `rowBytes row ++ salt` (`DomainSep.saltedRowBytes`).

So the oracle type and the leaves of the oracle (`Array K`) are those of the non-hiding chain; a
salted opening is a plain opening over `K` at the dimensions `dimsZk sw dims`
(`HidingModel.lean`).

## Main definitions

* `inputHasherZk`, `friHasherZk`: the ideal salted hashers.
* `SAttemptPrunedZk`, `BAttemptPrunedZk`: an attempt against the hiding verifier with pruned salted
  openings (`HidingMultiProof S (PrunedPaths D)`).
* `verifyTensorMultiArityPrunedAcceptsZk`, `batchTensorMultiArityPrunedAcceptsZk` (and the sponge
  versions `…SpongeAcceptsZk`, the binary `verifyTensorPrunedAcceptsZk`,
  `batchTensorPrunedAcceptsZk`, `…SpongeAcceptsZk`): **the hiding verifiers against an oracle**,
  `verifyTensorMultiArityZk prm`, `verifyBatchTensorMultiArityZk prm`, `verifyTensorZk prm`,
  `verifyBatchTensorZk prm` with `hidingMmcs (prunedMmcs (inputHasherZk …))` and
  `hidingMmcs (prunedMmcs (friHasherZk …))`.
* `saltValsAt`, `saltsK`: the salts of a query, and the salt rows a query appends, in `K`.
* `modelProofMultiZk`: the compiled proof data (`MultiProofZk`) of an executable hiding opening
  proof, given the query indices.
* `nextMsgTensorMultiZk`: the chain of a hiding shard (`openingClaimsZk` values, the opening
  protocol of the hiding claim shape `hidingShape`).
* `restoreShardPathsMultiHashMZk`: the restoration of the pruned salted paths of a shard at the
  salted dimensions, as hash queries.
* `shardCompTensorMultiPrunedSpongeZk`: the oracle queries of verifying one hiding shard: the
  sponge chain, the restoration, then `verifyWithTensorZk`.
* `experimentTensorMultiStarkPrunedSpongeZk`, `batchExperimentTensorMultiStarkPrunedSpongeZk`:
  the soundness experiments.

## Main results

* `queryBound_shardCompTensorMultiPrunedSpongeZk`: one hiding shard makes at most
  `shardQueriesPrunedSponge sys B (twoAdicity F)` queries, the bound of the non-hiding shard.
* `queryBound_experimentTensorMultiStarkPrunedSpongeZk`,
  `queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk`: `Q + shardQueriesPrunedSponge …`
  and `Q + B.shards * shardQueriesPrunedSponge …`.
* `outcome_shardsCompTensorMultiPrunedSpongeZk`: every shard of a batch run has its own run.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge queryBound_mapHashToSponge)

/-! ## The ideal salted hashers -/

section Hashers

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- The ideal hasher of the salted input commitments: a leaf of base-field values and salts is
hashed as the row of their values in `K`, a salt `s` read as the values `ι s`. -/
def inputHasherZk (m : FieldModel F EF K) {sw : ℕ} (ι : S → Vector K sw) (H : MerkleHasher K D) :
    MerkleHasher (F ⊕ S) D where
  hashRows xs := H.hashRows (xs.flatMap (Sum.elim (fun a => #[m.base.toModel a])
    fun s => (ι s).toArray))
  compress := H.compress

/-- The ideal hasher of the salted commitments of the folding rounds: every extension-field value
of a leaf is hashed as its base coordinates in `K`, in order (the flattening of
`ExtensionMmcs`), and a salt `s` as the values `ι s`. -/
def friHasherZk (m : FieldModel F EF K) {sw : ℕ} (ι : S → Vector K sw) (H : MerkleHasher K D) :
    MerkleHasher (EF ⊕ S) D where
  hashRows xs := H.hashRows (xs.flatMap (Sum.elim
    (fun e => (ExtensionOps.toBasis (F := F) e).map m.base.toModel) (fun s => (ι s).toArray)))
  compress := H.compress

end Hashers

/-! ## The salts of a query -/

section Salts

variable {S K : Type}

/-- The salts of the query at `index`, one per height group, tallest first; `none` if a salt is
missing. -/
def saltValsAt (dims : List Dimensions) (salts : Array (Array S)) (indices : Array ℕ)
    (index : ℕ) : Option (List S) :=
  let top := Merkle.maxLogHeight dims
  (saltGroups dims).zipIdx.mapM fun (h, g) => do
    let pos ← (saltNodes (top - h) indices).idxOf? (index >>> (top - h))
    (salts[g]?).bind (·[pos]?)

private theorem mapM_option_map {α β γ : Type} (f : α → Option β) (g : β → γ) :
    ∀ l : List α, l.mapM (fun a => (f a).map g) = (l.mapM f).map (List.map g)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, mapM_option_map f g l]
    cases f a <;> cases l.mapM f <;> rfl

/-- The salt rows of `saltRowsAt` are the salts of `saltValsAt`, each as a row of one entry. -/
theorem saltRowsAt_eq {T : Type} (dims : List Dimensions) (salts : Array (Array S))
    (indices : Array ℕ) (index : ℕ) :
    saltRowsAt (T := T) dims salts indices index =
      (saltValsAt dims salts indices index).map (List.map fun s => #[Sum.inr s]) := by
  unfold saltRowsAt saltValsAt
  dsimp only
  rw [← mapM_option_map]
  refine congrArg (fun f => List.mapM f _) (funext fun p => ?_)
  rcases p with ⟨h, g⟩
  dsimp only
  cases (saltNodes (Merkle.maxLogHeight dims - h) indices).idxOf?
      (index >>> (Merkle.maxLogHeight dims - h)) with
  | none => rfl
  | some pos =>
    cases hs : (salts[g]?).bind (·[pos]?) <;> simp [hs]

/-- The salt rows a query appends, in `K`: one row `(ι s).toArray` per salt; none if a salt is
missing. -/
def saltsK {sw : ℕ} (ι : S → Vector K sw) (dims : Array Dimensions) (salts : Array (Array S)) (indices : Array ℕ)
    (index : ℕ) : Array (Array K) :=
  ((saltValsAt dims.toList salts indices index).getD []).toArray.map fun s => (ι s).toArray

end Salts

/-! ## The compiled proof data of a hiding opening proof -/

section ModelProof

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-- The query indices of input batch `b` of a shape: the query indices shifted to the tallest
matrix of the batch. -/
def inputIndicesZk (params : FriParams) (shape : ClaimShape) (index : Fin params.numQueries → ℕ)
    (b : ℕ) : Array ℕ :=
  Array.ofFn fun t => index t >>> (logMaxHeight params.logBlowup shape -
    Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList)

/-- The query indices of folding round `i`. -/
def commitIndicesZk (params : FriParams) (arities : List ℕ) (index : Fin params.numQueries → ℕ)
    (i : ℕ) : Array ℕ :=
  Array.ofFn fun t => index t >>> cumLogArity arities (i + 1)

/-- The dimensions of the committed matrix of folding round `i`, as the executable verifier
states them. -/
def commitDimsExec (params : FriParams) (shape : ClaimShape) (arities : List ℕ) (i : ℕ) :
    Array Dimensions :=
  #[⟨2 ^ arities.getD i 1, logMaxHeight params.logBlowup shape - cumLogArity arities (i + 1)⟩]

/-- **The compiled proof data of an executable hiding opening proof**, at the query indices
`index`: the opened rows and the sibling values in `K` (as `modelProofMulti`), the paths given by
`ip` and `cp` from the inner opening proofs, and the salt rows in `K` that the salted openings
append to every opening. -/
def modelProofMultiZk (m : FieldModel F EF K) {sw : ℕ} (ι : S → Vector K sw) (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ) {IP CP : Type} (ip : IP → Array (List D))
    (cp : CP → Array (List D))
    (proof : FriProof F EF D (HidingMultiProof S IP) (HidingMultiProof S CP))
    (index : Fin params.numQueries → ℕ) : MultiProofZk K D shape.length params.numQueries where
  inputRows := fun b t => ((queryRows proof t.val).getD b.val #[]).map (·.map m.base.toModel)
  inputPaths := fun b t =>
    match proof.inputOpenings[b.val]? with
    | some o => (ip o.openingProof.pruned).getD t.val []
    | none => []
  siblings := fun i t => (siblingsMulti proof i t.val).map m.ext.toModel
  commitPaths := fun i t =>
    match proof.commitPhaseOpenings[i]? with
    | some o => (cp o.openingProof.pruned).getD t.val []
    | none => []
  inputSalts := fun b t =>
    match proof.inputOpenings[b.val]? with
    | some o => saltsK ι (batchDims params.logBlowup (shape.getD b.val []))
        o.openingProof.salts (inputIndicesZk params shape index b.val)
        ((inputIndicesZk params shape index b.val).getD t.val 0)
    | none => #[]
  commitSalts := fun i t =>
    match proof.commitPhaseOpenings[i]? with
    | some o => saltsK ι (commitDimsExec params shape arities i) o.openingProof.salts
        (commitIndicesZk params arities index i) ((commitIndicesZk params arities index i).getD t.val 0)
    | none => #[]

end ModelProof

/-! ## Attempts and paths -/

section Attempts

variable {F EF D S : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]

/-- An attempt against the single-shard hiding verifier, with pruned salted openings. -/
structure SAttemptPrunedZk (F EF D S : Type) where
  /-- The public claims. -/
  claims : Array (Array F)
  /-- The proof. -/
  proof : Proof F EF D (HidingMultiProof S (PrunedPaths D)) (HidingMultiProof S (PrunedPaths D))

/-- An attempt against the hiding batch verifier, with pruned salted openings. -/
abbrev BAttemptPrunedZk (F EF D S : Type) : Type :=
  BatchProof F EF D (HidingMultiProof S (PrunedPaths D)) (HidingMultiProof S (PrunedPaths D))

/-- The preamble of a single-shard hiding attempt. -/
def SAttemptPrunedZk.preamble (a : SAttemptPrunedZk F EF D S) : BatchPreamble F D :=
  ⟨#[⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩], #[]⟩

/-- Replace the pruned paths of the salted openings of a proof by explicit per-query paths,
keeping the salts. -/
def _root_.Cryptix.CertiFRI.Stark.Proof.withPathsZk
    (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D)) (HidingMultiProof S (PrunedPaths D)))
    (inPaths comPaths : Array (Array (List D))) :
    Proof F EF D (HidingMultiProof S (Array (List D))) (HidingMultiProof S (Array (List D))) where
  active := proof.active
  stage1Commit := proof.stage1Commit
  stage2Commit := proof.stage2Commit
  quotientCommit := proof.quotientCommit
  intermediateAccumulators := proof.intermediateAccumulators
  logDegrees := proof.logDegrees
  quotientOpened := proof.quotientOpened
  preprocessedOpened := proof.preprocessedOpened
  stage1Opened := proof.stage1Opened
  stage2Opened := proof.stage2Opened
  openingProof :=
    { commitPhaseCommits := proof.openingProof.commitPhaseCommits
      commitPowWitnesses := proof.openingProof.commitPowWitnesses
      inputOpenings := proof.openingProof.inputOpenings.mapIdx fun i o =>
        { openedValues := o.openedValues
          openingProof := ⟨o.openingProof.salts, inPaths.getD i #[]⟩ }
      commitPhaseOpenings := proof.openingProof.commitPhaseOpenings.mapIdx fun i o =>
        { logArity := o.logArity
          siblingValues := o.siblingValues
          openingProof := ⟨o.openingProof.salts, comPaths.getD i #[]⟩ }
      finalPoly := proof.openingProof.finalPoly
      queryPowWitness := proof.openingProof.queryPowWitness }

end Attempts

/-! ## The hiding verifiers against an oracle -/

section Accepts

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)

/-- **`Stark.verifyTensorMultiArityZk` with salted pruned openings against an oracle `f`.** -/
noncomputable def verifyTensorMultiArityPrunedAcceptsZk
    (f : ∀ x, STAns F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) : Bool :=
  Stark.verifyTensorMultiArityZk prm
    (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf f))))
    (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf f))))
    (uChallengerTensor f M.toFieldModel) UStateTensor.init sys a.claims a.proof

/-- **`Stark.verifyBatchTensorMultiArityZk` with salted pruned openings against an oracle
`f`.** -/
noncomputable def batchTensorMultiArityPrunedAcceptsZk
    (f : ∀ x, STAns F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) : Bool :=
  Stark.verifyBatchTensorMultiArityZk prm
    (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf f))))
    (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf f))))
    (uChallengerTensor f M.toFieldModel) UStateTensor.init sys a

/-- **`Stark.verifyTensorZk` (binary folding) with salted pruned openings against an oracle
`f`.** -/
noncomputable def verifyTensorPrunedAcceptsZk
    (f : ∀ x, STAns F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) : Bool :=
  Stark.verifyTensorZk prm
    (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf f))))
    (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf f))))
    (uChallengerTensor f M.toFieldModel) UStateTensor.init sys a.claims a.proof

/-- **`Stark.verifyBatchTensorZk` (binary folding) with salted pruned openings against an oracle
`f`.** -/
noncomputable def batchTensorPrunedAcceptsZk
    (f : ∀ x, STAns F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) : Bool :=
  Stark.verifyBatchTensorZk prm
    (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf f))))
    (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf f))))
    (uChallengerTensor f M.toFieldModel) UStateTensor.init sys a

/-- The multi-arity single-shard hiding verifier against an incremental sponge `f`. -/
noncomputable def verifyTensorMultiArityPrunedSpongeAcceptsZk
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) : Bool :=
  verifyTensorMultiArityPrunedAcceptsZk M sys prm ι (spongeToFS s₀ f) a

/-- The multi-arity hiding batch verifier against an incremental sponge `f`. -/
noncomputable def batchTensorMultiArityPrunedSpongeAcceptsZk
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) : Bool :=
  batchTensorMultiArityPrunedAcceptsZk M sys prm ι (spongeToFS s₀ f) a

/-- The binary single-shard hiding verifier against an incremental sponge `f`. -/
noncomputable def verifyTensorPrunedSpongeAcceptsZk
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) : Bool :=
  verifyTensorPrunedAcceptsZk M sys prm ι (spongeToFS s₀ f) a

/-- The binary hiding batch verifier against an incremental sponge `f`. -/
noncomputable def batchTensorPrunedSpongeAcceptsZk
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) : Bool :=
  batchTensorPrunedAcceptsZk M sys prm ι (spongeToFS s₀ f) a

end Accepts

/-! ## The chain of a hiding shard and its verification -/

section Chain

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (B : Bounds)

/-- **Raw message of round `i` of the chain of a hiding shard**: that of
`nextMsgTensorMulti`, with the opened values of `openingClaimsZk` and the opening protocol at
the hiding claim shape. -/
noncomputable def nextMsgTensorMultiZk {IP CP : Type} (proof : Proof F EF D IP CP)
    (m0 mid : RawMsg F EF D) :
    (i : ℕ) → Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D
  | 0, _ => m0
  | 1, t => [.ext (rep M (tLastField t))]
  | 2, t => .ext (rep M (tLastField t)) :: (mid ++ secondMessage proof)
  | 3, _ => [.digest proof.quotientCommit]
  | 4, t => (claimValues (openingClaimsZk sys proof (rep M (tLastField t)))).toList.map .ext
  | j + 5, _ => messagesMulti sys.fri
      (scheduleOfShape sys.fri
        (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
      #[] #[] #[] proof.openingProof (j + 1)

/-- The salted pruned paths of input batch `b` of a hiding proof. -/
def prunedInputZk {IP CP : Type} (proof : FriProof F EF D (HidingMultiProof S IP) CP) (dflt : IP)
    (b : ℕ) : IP :=
  match proof.inputOpenings[b]? with
  | some o => o.openingProof.pruned
  | none => dflt

/-- The salted pruned paths of folding round `i` of a hiding proof. -/
def prunedCommitZk {IP CP : Type} (proof : FriProof F EF D IP (HidingMultiProof S CP)) (dflt : CP)
    (i : ℕ) : CP :=
  match proof.commitPhaseOpenings[i]? with
  | some o => o.openingProof.pruned
  | none => dflt

/-- **The restoration of pruned salted paths against compiled parameters**, as hash queries: for
every input batch and every folding round, `restorePathsM` at the salted dimensions `dimsZk sw`, on
the opened rows followed by their salt rows. -/
noncomputable def restorePathsZkM (P : Compiled.MultiParams K) (sw W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D) :
    OracleComp (HashOnlyAnswer K D) (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  (mapM_oc (fun b : Fin P.batches =>
      restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        (dimsZk sw (P.dims b))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun k => pf0.inputRows b k ++ pf0.inputSalts b k)
        (inPr b.val))
    (List.finRange P.batches)).bind fun inOpts =>
    (mapM_oc (fun i : ℕ =>
        restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
          (dimsZk sw (P.commitDims i))
          (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mo coord pf0.toMultiProof msg0 rT βM (idxM k) k i)] ++
              pf0.commitSalts i k)
          (comPr i))
      (List.range P.rounds)).bind fun comOpts =>
      match inOpts.mapM id, comOpts.mapM id with
      | some inL, some comL => .pure (some (inL.toArray, comL.toArray))
      | _, _ => .pure none

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- The restoration makes at most `P.verifierQueries` hash queries. -/
theorem queryBound_restorePathsZkM (P : Compiled.MultiParams K) (sw W Mo : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W)
    (pf0 : MultiProofZk K D P.batches P.queries) (msg0 : Compiled.Msg K D P.batches)
    (rT : TensorChal K W Mo) (βM : ℕ → K) (idxM : Fin P.queries → ℕ)
    (inPr comPr : ℕ → PrunedPaths D) :
    (restorePathsZkM P sw W Mo coord pf0 msg0 rT βM idxM inPr comPr).QueryBound
      P.verifierQueries := by
  unfold restorePathsZkM
  refine (QueryBound.bind
    (n := P.batches * (P.queries * (3 * P.n + 1)))
    (m := P.rounds * (P.queries * (3 * P.n + 1)) + 0)
    ?_ fun _ =>
      QueryBound.bind (n := P.rounds * (P.queries * (3 * P.n + 1))) (m := 0)
        ?_ fun _ => ?_).mono ?_
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun b => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn, maxLogHeight_dimsZk sw]
      have hle := P.height_le b
      exact Nat.mul_le_mul_left _ (by omega)) (List.finRange _)).mono ?_
    rw [List.length_finRange]
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun i => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn, maxLogHeight_dimsZk sw]
      have hdim : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
        simp only [Compiled.MultiParams.commitDims, List.toList_toArray, Merkle.maxLogHeight]
        omega
      exact Nat.mul_le_mul_left _ (by omega)) (List.range _)).mono ?_
    rw [List.length_range]
  · split <;> exact queryBound_pure _ 0
  · simp only [Compiled.MultiParams.verifierQueries]; ring_nf; omega

/-- **The restoration of the pruned salted paths of a hiding shard**: `restorePathsZkM` at the
compiled parameters of the hiding claim shape, with the challenges of the chain `t`. -/
noncomputable def restoreShardPathsMultiHashMZk
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    OracleComp (HashOnlyAnswer K D) (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  let shape := hidingShape sys M.extData.d prm pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri _ htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let ζ := rep M (tFieldAt (chalsOf t) 3)
  let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  restorePathsZkM P sw W Mopen (tensorCoordMulti sys.fri shape arities)
    (modelProofMultiZk M.toFieldModel ι sys.fri shape arities (fun _ => #[]) (fun _ => #[])
      pproof.openingProof idxM)
    (viewMulti M.toFieldModel sys.fri shape arities
      (messagesMulti sys.fri arities
        ((openingClaimsZk sys pproof ζ).map (·.commitment))
        (claimPoints (openingClaimsZk sys pproof ζ))
        (claimValues (openingClaimsZk sys pproof ζ))
        pproof.openingProof 0))
    (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4))
    (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) idxM
    (prunedInputZk pproof.openingProof ⟨#[]⟩) (prunedCommitZk pproof.openingProof ⟨#[]⟩)

/-- **The oracle queries of verifying one hiding shard on a sponge oracle**: the sponge chain of
the shard (`nextMsgTensorMultiZk`), the restoration of its salted paths, then the compiled
salted verifier `verifyWithTensorZk` on the restored proof. -/
noncomputable def shardCompTensorMultiPrunedSpongeZk
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (m0 mid : RawMsg F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  if h : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) then
    let shape := hidingShape sys M.extData.d prm pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri _ h)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    (deriveSpongeA s₀ (nextMsgTensorMultiZk M sys prm pproof m0 mid)
      (starkSpongeDigCap B) (4 + (P.rounds + 2))).bind fun
      | none => .pure false
      | some (_, t) =>
        (mapHashToSponge (restoreShardPathsMultiHashMZk M sys prm ι hcap pproof h t)).bind fun
          | none => .pure false
          | some (inPaths, comPaths) =>
            let proof := pproof.withPathsZk inPaths comPaths
            let ζ := rep M (tFieldAt (chalsOf t) 3)
            let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
              (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
            mapHashToSponge
              (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W Mopen
                (tensorCoordMulti sys.fri shape arities)
                (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id
                  proof.openingProof idxM)
                (fun j => viewMulti M.toFieldModel sys.fri shape arities
                  (messagesMulti sys.fri arities
                    ((openingClaimsZk sys proof ζ).map (·.commitment))
                    (claimPoints (openingClaimsZk sys proof ζ))
                    (claimValues (openingClaimsZk sys proof ζ))
                    proof.openingProof j))
                (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4))
                (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0)
                idxM)
  else .pure false

-- The claim counts `numClaims` of the FRI parameters are lengths of `levelClaims` lists. With
-- `levelClaims` folded, the types indexed by them unify syntactically instead of by evaluating the
-- claim list of a symbolic shape.
attribute [local irreducible] levelClaims in
omit [DecidableEq F] [DecidableEq EF] in
/-- **One hiding shard makes no more queries than a non-hiding one.** -/
theorem queryBound_shardCompTensorMultiPrunedSpongeZk
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (m0 mid : RawMsg F EF D) :
    (shardCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys prm ι hcap B pproof m0 mid).QueryBound
      (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  by_cases h : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)
  swap
  · rw [shardCompTensorMultiPrunedSpongeZk, dite_eq_right h]
    exact queryBound_pure _ _
  · rw [shardCompTensorMultiPrunedSpongeZk, dite_eq_left h]
    dsimp only
    let P := modelParamsMulti M.toFieldModel sys.fri
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees))
      (M.wellFormed sys.fri _ h) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
    have hbatches : P.batches ≤ 4 := by
      show (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees).length ≤ 4
      unfold hidingShape
      cases sys.preprocessedCommit <;> exact Nat.le_of_ble_eq_true rfl
    have hsteps : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have hvq : P.verifierQueries ≤
        (4 + TwoAdicOps.twoAdicity (F := F)) *
          (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
      unfold Compiled.MultiParams.verifierQueries
      exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
    refine QueryBound.mono
      ((queryBound_deriveSpongeA s₀ _ _ _).bind (m := P.verifierQueries + P.verifierQueries)
        fun optD => ?_) ?_
    · rcases optD with _ | ⟨_, t⟩
      · exact queryBound_pure _ _
      · refine (queryBound_mapHashToSponge
          (queryBound_restorePathsZkM _ _ _ _ _ _ _ _ _ _ _ _)).bind
          (m := P.verifierQueries) fun optR => ?_
        rcases optR with _ | ⟨inPaths, comPaths⟩
        · exact queryBound_pure _ P.verifierQueries
        · apply queryBound_mapHashToSponge
          exact queryBound_verifyWithTensorZk _ _ _ _ _ _ _ _ _ _
    · exact Nat.add_le_add hsteps (by omega)

/-- The soundness experiment of the single-shard hiding verifier on a sponge oracle. -/
noncomputable def experimentTensorMultiStarkPrunedSpongeZk {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → SAttemptPrunedZk F EF D S) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B (attempt a).proof
      (firstMessage sys (attempt a).proof (attempt a).claims) []).bind fun b => .pure (a, b)

/-- Sequential verification of the shards of a hiding batch on a sponge oracle. -/
noncomputable def shardsCompTensorMultiPrunedSpongeZk (m0 : RawMsg F EF D) :
    List (Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) → ℕ →
      OracleComp (STAnsSponge F EF D K fslots slots width) Bool
  | [], _ => .pure true
  | pproof :: rest, i =>
    (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B pproof m0 [observeNat i]).bind
      fun b => (shardsCompTensorMultiPrunedSpongeZk m0 rest (i + 1)).bind fun b' =>
        .pure (b && b')

/-- The soundness experiment of the hiding batch verifier on a sponge oracle. -/
noncomputable def batchExperimentTensorMultiStarkPrunedSpongeZk {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → BAttemptPrunedZk F EF D S) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardsCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B
      (batchFirstMessage sys (attempt a).preamble)
      ((attempt a).proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_experimentTensorMultiStarkPrunedSpongeZk {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPrunedZk F EF D S) :
    (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt).QueryBound
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B _ _ _).bind fun _ =>
      queryBound_pure _ 0

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompTensorMultiPrunedSpongeZk (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D)))) (i : ℕ) :
    (shardsCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys prm ι hcap B m0 proofs i).QueryBound
      (proofs.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots)
        (width := width) s₀ M sys prm ι hcap B m0 (pproof :: rest) i).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B pproof m0 _).bind
        fun _ => (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt).QueryBound
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).bind fun _ => queryBound_pure _ 0

/-- Every shard of a run of a hiding batch has its own run, within the batch run. -/
theorem outcome_shardsCompTensorMultiPrunedSpongeZk (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D)))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B m0 proofs i₀) l b l')
    (k : ℕ) {pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B pproof m0
        [observeNat (i₀ + k)]) l₀ b' l₁ ∧ l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompTensorMultiPrunedSpongeZk] at h
    obtain ⟨b₁, l₁, h₁, h⟩ := outcome_bind.mp h
    obtain ⟨b₂, l₂, h₂, h₃⟩ := outcome_bind.mp h
    obtain ⟨-, rfl⟩ := h₃
    cases k with
    | zero =>
      obtain rfl : p = pproof := by simpa using hk
      exact ⟨l, b₁, l₁, h₁, h₂.prefix⟩
    | succ k =>
      obtain ⟨l₀, b', l₁', h', hp⟩ := ih (i₀ + 1) h₂ k (by simpa using hk)
      have e : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [e] at h'
      exact ⟨l₀, b', l₁', h', hp⟩

end Chain

end Cryptix.CertiFRI.Exec.Stark
