import CertiFriProofs.Exec.Stark.ShardGoodPinned

/-!
# Soundness of the pinned batch verifier over the incremental sponge (binary arity)

The probability bound for the pinned batch verifier with pruned Merkle paths
(`CertiFri/Stark/Pinned.lean`, `verifyBatchTensorPinned` = `verifyBatchPinned false`), run
against the incremental sponge oracle (`Exec/Stark/SpongeGoodLogTensor.lean`, `spongeToFS`), in
the Johnson regime, for any number of circuits and shards.

## The experiment

The adversary outputs a pinned batch proof; for every shard, the experiment derives the chain of
the shard (`nextMsgPinned`: the shared rounds `z₀`, `β`, `γ`, then the rounds of the shard),
restores the pruned Merkle paths of its opening proof (`restorePinnedPathsHashM`) and runs the
compiled verifier of the opening protocol of the pinned shape on the hash oracle
(`shardCompPinnedPrunedSponge`). Its queries are counted in `shardQueriesPinnedSponge`.

## The event

`BatchViolatesPinnedJ`: no choice of one tuple per pair (shard, active circuit), each in its
circuit's Johnson ball under the committed rows of the log and satisfying every constraint, whose
stage-1 projections take the values the verifier absorbed at `z₀` (`SelPinned`), has balanced
lookup messages over the whole batch (`batchItemsJ`).

## Main results

* `unprune_checkPinned`: an accepted shard with pruned paths has its paths restored by the
  experiment, and the restored proof passes the checks with Merkle paths.
* `shard_goodPinnedPrunedSponge`: deterministic soundness of one shard in a good log.
* `verifyBatchPinnedPrunedSpongeJ_good`: deterministic soundness of an accepted batch in a good
  log: the event fails.
* `soundness_verifyBatchPinnedPrunedSpongeJ`: **the probability bound**
  `N' * εmax + 3 * N' ^ 2 / (2 * |D|)`, `N' = Q + B.shards * shardQueriesPinnedSponge`, for
  `εmax` above every round error `roundErrP`.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle
  CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  projHashLog_append projHashLog_dlookup queryBound_mapHashToSponge run_mapHashToSponge
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Budgets and the computations of the experiment -/

section Comp

/-- Per-round digest budget of the chain of a shard of the pinned verifier: that of the verifier
without pinning (`starkSpongeDigCap`) after the round of the claimed values, which carries none. -/
def pinnedSpongeDigCap (B : Bounds) (j : ℕ) : ℕ :=
  if j = 1 then 0 else starkSpongeDigCap B (j - 1)

/-- Maximum number of sponge steps of the chain of a shard of the pinned verifier with at most `n`
folding rounds. -/
def pinnedSpongeMaxSteps (B : Bounds) (n : ℕ) : ℕ :=
  deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (n + 2))

/-- Total oracle queries of verifying one pruned shard of the pinned verifier against a sponge
oracle. -/
def shardQueriesPinnedSponge (sys : System F D) (B : Bounds) (n : ℕ) : ℕ :=
  pinnedSpongeMaxSteps B n + 2 * ((4 + n) * (sys.fri.numQueries * (3 * n + 1)))

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (B : Bounds)

/-- The restoration of the pruned Merkle paths of the opening proof of a shard of the pinned
verifier, on the hash oracle, at the challenges of its chain `t`: `z₀` (round `0`), `ζ` (round
`4`), the tensor challenges (round `5`), the folding challenges and the query indices. -/
noncomputable def restorePinnedPathsHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (5 + ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) :
    OracleComp (HashOnlyAnswer K D) (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let basePf := modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  let ζ := rep M (tFieldAt (chalsOf t) 4)
  let z0 := rep M (tFieldAt (chalsOf t) 0)
  let msg0 := view M.toFieldModel sys.fri shape
    (messages sys.fri shape
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
      (claimValues (openingClaimsPinned sys pproof ζ z0 pins)) pproof.openingProof 0)
  let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
  let β := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
  let idx := fun k : Fin P.queries => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  let inComp := mapM_oc (fun b : Fin P.batches =>
    let dims := P.dims b
    let indices := Array.ofFn fun k : Fin P.queries =>
      idx k >>> (P.n - Merkle.maxLogHeight dims.toList)
    let rows := Array.ofFn (basePf.inputRows b)
    let ppr : PrunedPaths D :=
      match pproof.openingProof.inputOpenings[b.val]? with
      | some o => o.openingProof
      | none => ⟨#[]⟩
    restorePathsM (Msg := Empty) (Chal := fun _ => PUnit) dims indices rows ppr)
    (List.finRange P.batches)
  let comComp := mapM_oc (fun i : ℕ =>
    let dims := P.commitDims i
    let indices := Array.ofFn fun k : Fin P.queries => idx k >>> (i + 1)
    let rows := Array.ofFn fun k : Fin P.queries =>
      #[#[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT β (idx k) k i).1,
          (P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT β (idx k) k i).2]]
    let ppr : PrunedPaths D :=
      match pproof.openingProof.commitPhaseOpenings[i]? with
      | some o => o.openingProof
      | none => ⟨#[]⟩
    restorePathsM (Msg := Empty) (Chal := fun _ => PUnit) dims indices rows ppr)
    (List.range P.rounds)
  inComp.bind fun inOpts =>
    comComp.bind fun comOpts =>
      match inOpts.mapM id, comOpts.mapM id with
      | some inPaths, some comPaths => .pure (some (inPaths.toArray, comPaths.toArray))
      | _, _ => .pure none

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_restorePinnedPathsHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (5 + ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) :
    (restorePinnedPathsHashM M sys pproof pins htwo t).QueryBound
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).verifierQueries := by
  unfold restorePinnedPathsHashM
  dsimp only
  set P := modelParams M.toFieldModel sys.fri
    (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) (M.wellFormed sys.fri _ htwo)
  refine (QueryBound.bind
    (n := P.batches * (P.queries * (3 * P.n + 1)))
    (m := P.rounds * (P.queries * (3 * P.n + 1)) + 0)
    ?_ fun _ =>
      QueryBound.bind (n := P.rounds * (P.queries * (3 * P.n + 1))) (m := 0)
        ?_ fun _ => ?_).mono ?_
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun b => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hle := P.height_le b
      dsimp only [P] at hle ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.finRange _)).mono ?_
    rw [List.length_finRange]
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun i => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hdim : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
        simp only [Compiled.Params.commitDims, List.toList_toArray, Merkle.maxLogHeight]
        omega
      dsimp only [P] at hdim ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.range _)).mono ?_
    rw [List.length_range]
  · split <;> exact queryBound_pure _ 0
  · dsimp only [P]; simp only [Compiled.Params.verifierQueries]; ring_nf; omega

/-- **The oracle queries of verifying one pruned shard of the pinned verifier on a sponge
oracle**: derive the chain of the shard (`nextMsgPinned`), restore the pruned paths, and run the
compiled verifier of the opening protocol of the pinned shape. -/
noncomputable def shardCompPinnedPrunedSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) : OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  if h : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) then
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ h)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    (deriveSpongeA s₀ (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins)
      (pinnedSpongeDigCap B) (5 + (P.rounds + 2))).bind fun
      | none => .pure false
      | some (_, t) =>
        (mapHashToSponge (restorePinnedPathsHashM M sys pproof pins h t)).bind fun
          | none => .pure false
          | some (inPaths, comPaths) =>
            let proof := pproof.withPaths inPaths comPaths
            let ζ := rep M (tFieldAt (chalsOf t) 4)
            let z0 := rep M (tFieldAt (chalsOf t) 0)
            mapHashToSponge
              (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
                (tensorCoord sys.fri shape)
                (modelProof M.toFieldModel sys.fri shape proof.openingProof)
                (fun j => view M.toFieldModel sys.fri shape
                  (messages sys.fri shape
                    ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
                    (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
                    (claimValues (openingClaimsPinned sys proof ζ z0 pins))
                    proof.openingProof j))
                (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
                (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
                (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
                  (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n))
  else .pure false

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardCompPinnedPrunedSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) :
    (shardCompPinnedPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B pproof m0 pm mid pins).QueryBound
      (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  unfold shardCompPinnedPrunedSponge
  split
  · next h =>
    dsimp only
    let P := modelParams M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) (M.wellFormed sys.fri _ h)
    have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
    have hbatches : P.batches ≤ 4 := by
      show (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length ≤ 4
      unfold starkShapePinned
      cases sys.preprocessedCommit <;> exact Nat.le_of_ble_eq_true rfl
    have hsteps : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤
        pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have hvq : P.verifierQueries ≤
        (4 + TwoAdicOps.twoAdicity (F := F)) *
          (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
      unfold Compiled.Params.verifierQueries
      exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
    refine QueryBound.mono
      ((queryBound_deriveSpongeA s₀ _ _ _).bind (m := P.verifierQueries + P.verifierQueries)
        fun optD => ?_) ?_
    · rcases optD with _ | ⟨_, t⟩
      · exact queryBound_pure _ _
      · refine (queryBound_mapHashToSponge
          (queryBound_restorePinnedPathsHashM M sys pproof pins h t)).bind
          (m := P.verifierQueries) fun optR => ?_
        rcases optR with _ | ⟨inPaths, comPaths⟩
        · exact queryBound_pure _ _
        · exact queryBound_mapHashToSponge (P.queryBound_verifyWithTensor _ _ _ _ _ _ _ _)
    · unfold shardQueriesPinnedSponge
      exact Nat.add_le_add hsteps (by omega)
  · exact queryBound_pure _ _

/-- A pinned batch proof with pruned Merkle paths. -/
abbrev PAttemptPruned (F EF D : Type) : Type :=
  PinnedBatchProof F EF D (PrunedPaths D) (PrunedPaths D)

/-- **`verifyBatchTensorPinned` with `prunedMmcs` against an incremental sponge oracle `f`.** -/
noncomputable def batchPinnedPrunedSpongeAccepts
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : PAttemptPruned F EF D) : Bool :=
  verifyBatchTensorPinned (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
    (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
    (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) UStateTensor.init sys a

/-- The shared challenges `z₀`, `β`, `γ` of a run of the pinned verifier against `f`. -/
noncomputable def pinnedChalsOf (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : PAttemptPruned F EF D) : EF × EF × EF :=
  let z := (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).sampleExt
    ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
      (batchFirstMessage sys a.batch.preamble))
  let lc := lookupChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
    ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll z.2
      (pinnedMessage a.pinned))
  (z.1, lc.1, lc.2.1)

/-- The coverage bounds of a pinned batch: those of its batch proof. -/
def BatchCoveredPinned (a : PAttemptPruned F EF D) : Prop := BatchCoveredPruned B a.batch

/-- **The joint violation event of the pinned batch verifier.** No choice of one tuple per pair
(shard, active circuit), each in its Johnson ball under the committed rows of the log and
satisfying every constraint of its circuit at the challenges of the run, whose stage-1
projections take at `z₀` the values the verifier absorbed, has balanced lookup messages over the
whole batch (`batchItemsJ`). -/
def BatchViolatesPinnedJ (θ : ℝ) (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : PAttemptPruned F EF D) : Prop :=
  ¬ ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    (∀ q ∈ shardPairs a.batch.preamble,
      InBall M sys (M.baseRows (spongeCommittedRow l)) q.2.1.active q.2.1.logDegrees
          q.2.1.stage1Commit (stage2Of a.batch.proofs q.1) (quotOf a.batch.proofs q.1) θ q.2.2
          (w q.1 q.2.2) ∧
        ¬ CircCFail M sys q.2.1.logDegrees
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2)
          (lookupSum (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
            (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2) (claimItems M q.2.1.claims))
          (accsOf M a.batch.proofs q.1) q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default)
            (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
      SelPinned sys a.batch.preamble (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
        (batchPinVals M a.pinned) (fun h p => projTuple1 _ (w h p)) ∧
      Balanced (batchItemsJ M sys a.batch.preamble fun h p => projTuple1 _ (w h p))

/-- The shards of a pinned batch, verified one after the other. -/
noncomputable def shardsCompPinnedSponge (m0 pm : RawMsg F EF D) (pinned : Array (Array (Array EF))) :
    List (Proof F EF D (PrunedPaths D) (PrunedPaths D)) → ℕ →
      OracleComp (STAnsSponge F EF D K fslots slots width) Bool
  | [], _ => .pure true
  | pproof :: rest, i =>
    (shardCompPinnedPrunedSponge s₀ M sys B pproof m0 pm [observeNat i] (pinned.getD i #[])).bind
      fun b => (shardsCompPinnedSponge m0 pm pinned rest (i + 1)).bind fun b' => .pure (b && b')

/-- **The experiment of the pinned batch verifier**: the adversary, then the verification of
every shard within the bounds. -/
noncomputable def batchExperimentPinnedSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → PAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardsCompPinnedSponge s₀ M sys B (batchFirstMessage sys (attempt a).batch.preamble)
      (pinnedMessage (attempt a).pinned) (attempt a).pinned
      ((attempt a).batch.proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompPinnedSponge (m0 pm : RawMsg F EF D)
    (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
    (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B m0 pm pinned proofs i).QueryBound
      (proofs.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B m0 pm pinned (pproof :: rest) i).QueryBound
        (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompPinnedPrunedSponge s₀ M sys B pproof m0 pm _ _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_batchExperimentPinnedSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PAttemptPruned F EF D) :
    (batchExperimentPinnedSponge s₀ M sys B adv attempt).QueryBound
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompPinnedSponge s₀ M sys B _ _ _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).bind fun _ => queryBound_pure _ 0

theorem outcome_shardsCompPinnedSponge (m0 pm : RawMsg F EF D) (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompPinnedSponge s₀ M sys B m0 pm pinned proofs i₀) l b l') (k : ℕ)
    {pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompPinnedPrunedSponge s₀ M sys B pproof m0 pm [observeNat (i₀ + k)]
        (pinned.getD (i₀ + k) #[])) l₀ b' l₁ ∧ l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompPinnedSponge] at h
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

end Comp

/-! ## Restoring the pruned paths of an accepted shard -/

section Unprune

variable (M : StarkModel F EF K) (sys : System F D)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem withPaths_nextMsgPinned (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (m0 pm mid : RawMsg F EF D) (pins : Array (Array EF)) (inPaths comPaths : Array (Array (List D))) :
    nextMsgPinned (fslots := fslots) (slots := slots) (width := width) M sys
        (pproof.withPaths inPaths comPaths) m0 pm mid pins =
      nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins := by
  funext i t
  rcases i with _ | _ | _ | _ | _ | _ | j <;> rfl

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **Restoring the pruned paths of an accepted shard of the pinned verifier.** If the checks of a
shard after the shared challenges accept a proof with pruned paths against an oracle `f`, at the
challenges of the chain of the shard, then the experiment's restoration of its paths succeeds
(for any hash oracle with the hasher of `f`), and the restored proof passes the same checks with
Merkle paths. -/
theorem unprune_checkPinned (hfixed : sys.FixedOk) (f : ∀ x, STAns F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true) (β γ acc z0 : EF) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer f (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA f (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer f (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA f (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
      (fsTranscriptA f (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hcheck : checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel) sys
      pproof s β γ acc z0 pins = true) :
    ∃ (htwo : logMaxHeight sys.fri.logBlowup
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
          TwoAdicOps.twoAdicity (F := F))
      (inPaths comPaths : Array (Array (List D))),
      (∀ g : ∀ x, HashOnlyAnswer K D x, hasherOf g = hasherOf f →
        (restorePinnedPathsHashM M sys pproof pins htwo
          (fsTranscriptA f (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins)
            (5 + ((modelParams M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (M.wellFormed sys.fri _ htwo)).rounds + 2)))).run g = some (inPaths, comPaths)) ∧
      checkAfterChallengesPinned false (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel)
        sys (pproof.withPaths inPaths comPaths) s β γ acc z0 pins = true := by
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width)
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms := fun j => next j (fsTranscriptA f next j)
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set ζ := Function.surjInv M.surj (answer f ms 4).field
  have hlast : ∀ j, tLastField (fsTranscriptA f next (j + 1)) = (answer f ms j).field :=
    tLastField_fsTranscriptA f next
  have hansN : ∀ n j, j < n → tAnsAt (chalsOf (fsTranscriptA f next n)) j = answer f ms j :=
    fun n j hj => tAnsAt_chalsOf_fsTranscriptA f next hj
  have hz0' : rep M (tFieldAt (chalsOf (fsTranscriptA f next 5)) 0) = z0 := by
    rw [hz0]; show rep M (tAnsAt _ 0).field = _; rw [hansN 5 0 (by omega)]; rfl
  have h3 : ms 3 = (.ext γ :: mid) ++ secondMessage pproof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA f next 3))) ::
      (mid ++ secondMessage pproof) = _
    rw [hlast 2, hγ]; rfl
  have h4 : ms 4 = [.digest pproof.quotientCommit] := rfl
  have h5 : ms (4 + 1) = (claimValues (openingClaimsPinned sys pproof ζ z0 pins)).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
      (rep M (tLastField (fsTranscriptA f next 5)))
      (rep M (tFieldAt (chalsOf (fsTranscriptA f next 5)) 0)) pins)).toList = _
    rw [hlast 4, hz0']; rfl
  have hsh : claimShape (openingClaimsPinned sys pproof ζ z0 pins) = shape := by
    rw [claimShape_openingClaimsPinned sys pproof hshape hfixed ζ z0 pins hpins, ← M.degree_eq]
  have hC : ∀ i < numRounds sys.fri shape,
      ms (4 + 1 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
    rw [show 4 + 1 + 1 + i = i + 6 by omega]
    show messages sys.fri shape #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
    rw [messages, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_sub_cancel]
    rfl
  have hF : ms (4 + 1 + 1 + numRounds sys.fri shape) =
      finalMessage (numRounds sys.fri shape) pproof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
    rw [show 4 + 1 + 1 + numRounds sys.fri shape = numRounds sys.fri shape + 6 by omega]
    show messages sys.fri shape #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
      (numRounds sys.fri shape + 1) = _
    rw [messages, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
    rfl
  obtain ⟨hαs, hζs, a4⟩ := mainChallenges_ufree
    (IP := (prunedMmcs (inputHasher M.toFieldModel (hasherOf f))).MultiProof)
    (CP := (prunedMmcs (friHasher M.toFieldModel (hasherOf f))).MultiProof) M f pproof hs h3 h4
  have hcheck' := hcheck
  simp only [checkAfterChallengesPinned, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte]
    at hcheck'
  obtain ⟨⟨⟨⟨hz, hpp⟩, htcap⟩, hv⟩, hc⟩ := hcheck'
  rw [hζs] at hz htcap hv
  rw [hαs, hζs] at hc
  have hact_ne : ¬ (activeIndices pproof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hne := claimValues_openingClaimsPinned_ne_nil sys pproof hshape
    (M.degree_eq ▸ M.extData.d_pos) ζ z0 pins
  have hpos : 0 < tensorNumChallenges (maxWidth (claimShape (openingClaimsPinned
      sys pproof ζ z0 pins))) + tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (claimShape (openingClaimsPinned sys pproof ζ z0 pins))) := by
    rw [hsh]
    exact pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne pproof.logDegrees
  obtain ⟨hu, hfs0, ch, hch0, hw, hcol, hopen, hcolW, hopenW, hβ, hpow, hidx⟩ :=
    verifyClaimsFromTensor_ufree M f (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) sys.fri
      (openingClaimsPinned sys pproof ζ z0 pins) pproof.openingProof a4
      (fun h => hne (List.map_eq_nil_iff.mp h)) hpos h5 (by rw [hsh]; exact hC)
      (by rw [hsh]; exact hF) hv
  have hfs := hfs0
  have hch := hch0
  rw [hsh] at hfs hch hw hcol hopen hcolW hopenW hβ hpow hidx
  rw [show (4 : ℕ) + 1 = 5 from rfl] at hcol hopen
  rw [show (4 : ℕ) + 1 + 1 = 6 from rfl] at hβ hpow hidx
  have htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) := by
    have h := hfs
    simp only [Fri.shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.2
  set P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  set t := fsTranscriptA f next (5 + (P.rounds + 2))
  have hans : ∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer f ms j := fun j hj =>
    hansN _ j hj
  have hζ_eq : rep M (tFieldAt (chalsOf t) 4) = ζ := by
    show rep M (tAnsAt (chalsOf t) 4).field = _
    rw [hans 4 (by omega)]; rfl
  have hz0_eq : rep M (tFieldAt (chalsOf t) 0) = z0 := by
    show rep M (tAnsAt (chalsOf t) 0).field = _
    rw [hans 0 (by omega), hz0]; rfl
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  set rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
  set βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
  set idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  set ζt := rep M (tFieldAt (chalsOf t) 4)
  set z0t := rep M (tFieldAt (chalsOf t) 0)
  set coms := (openingClaimsPinned sys pproof ζt z0t pins).map (·.commitment)
  set pts := claimPoints (openingClaimsPinned sys pproof ζt z0t pins)
  set vals := claimValues (openingClaimsPinned sys pproof ζt z0t pins)
  set msgM : ℕ → Compiled.Msg K D shape.length :=
    fun j => view M.toFieldModel sys.fri shape
      (messages sys.fri shape coms pts vals pproof.openingProof j)
  have hfs_t : Fri.shapeOk (F := F) sys.fri shape coms pts vals pproof.openingProof = true := by
    dsimp only [coms, pts, vals]; rw [hζ_eq, hz0_eq]; exact hfs
  have hw_t : verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf f))) sys.fri shape coms pts vals
      pproof.openingProof ch = true := by
    dsimp only [coms, pts, vals]; rw [hζ_eq, hz0_eq]; exact hw
  have hag0 : AgreesTensor M.toFieldModel sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM :=
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => by
        dsimp only [rT, tensorChalOfAns]
        rw [hans 5 (by omega)]
        have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
        have hg : ch.schedule.colChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer f ms 5).fieldAt b.val) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer f ms 5).fieldAt k)) (tensorNumChallenges W) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      openChals := fun b => by
        dsimp only [rT, tensorChalOfAns]
        rw [hans 5 (by omega)]
        have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
        have hg : ch.schedule.openChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer f ms 5).fieldAt (tensorNumChallenges W + b.val)) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer f ms 5).fieldAt (tensorNumChallenges W + k)))
            (tensorNumChallenges Mopen) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      beta := fun i hi => by
        dsimp only [βM]
        have hi' : i < P.rounds := hi
        rw [ite_eq_left hi', tFieldAt, hans (6 + i) (by omega), hβ, Transcript.getD_map_range,
          ite_eq_left hi, Function.surjInv_eq M.surj]
      index := fun k => by
        dsimp only [idxM]
        rw [hans (6 + P.rounds) (by omega), hidx, Transcript.getD_map_range, ite_eq_left k.isLt]
        rfl }
  obtain ⟨inPaths, comPaths, hinMapM, hcomMapM, hwithUnpruned⟩ :=
    unprune_verifyWithTensor_pruned M f sys.fri shape htwo coms pts vals pproof ch msgM rT βM idxM
      hfs_t hag0 hw_t
  refine ⟨htwo, inPaths, comPaths, fun g hg => ?_, ?_⟩
  · unfold restorePinnedPathsHashM
    simp only [run_bind, run_mapM_oc, run_restorePathsM, hg]
    erw [hinMapM, hcomMapM]
    simp
  · obtain ⟨hαw, hζw, -⟩ := mainChallenges_ufree
      (IP := (merkleMmcs (inputHasher M.toFieldModel (hasherOf f))).MultiProof)
      (CP := (merkleMmcs (friHasher M.toFieldModel (hasherOf f))).MultiProof) M f
      (pproof.withPaths inPaths comPaths) hs h3 h4
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte,
      verifyClaimsFromTensor, verifyFromTensor]
    rw [hζw, hαw]
    refine ⟨⟨⟨⟨hz, hpp⟩, htcap⟩, hu, ?_, ?_⟩, hc⟩
    · refine (withPaths_friShapeOk sys.fri _ _ _ _ pproof inPaths comPaths).trans ?_
      exact hfs0
    · have hwu := hwithUnpruned
      dsimp only [coms, pts, vals] at hwu
      rw [hζ_eq, hz0_eq] at hwu
      have hch_w : transcriptFromTensor (uChallengerTensor f M.toFieldModel)
          (mainChallenges (uChallengerTensor f M.toFieldModel) s
            (pproof.withPaths inPaths comPaths)).state sys.fri shape
          (claimValues (openingClaimsPinned sys pproof ζ z0 pins))
          (pproof.withPaths inPaths comPaths).openingProof = ch := hch.symm
      suffices ∀ sh : ClaimShape, sh = shape →
          verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
            (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) sys.fri sh
            ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
            (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
            (claimValues (openingClaimsPinned sys pproof ζ z0 pins))
            (pproof.withPaths inPaths comPaths).openingProof
            (transcriptFromTensor (uChallengerTensor f M.toFieldModel)
              (mainChallenges (uChallengerTensor f M.toFieldModel) s
                (pproof.withPaths inPaths comPaths)).state sys.fri sh
              (claimValues (openingClaimsPinned sys pproof ζ z0 pins))
              (pproof.withPaths inPaths comPaths).openingProof) = true from
        this _ hsh
      rintro sh rfl
      rw [hch_w]
      exact hwu

end Unprune

/-! ## One shard in a good log -/

section ShardSponge

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] [Field K] [DecidableEq K] in
private theorem digestsIn_messages_le_oneP {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    (digestsIn (messages params shape commitments points values proof (j + 1))).length ≤ 1 := by
  rw [messages, ite_eq_right (Nat.succ_ne_zero j)]
  split_ifs with hlt hcp hqp
  · simp [digestsIn]
  · simp [digestsIn]
  · simp [digestsIn, finalMessage, List.filterMap_map]
  · simp [digestsIn, finalMessage, List.filterMap_append, List.filterMap_map]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The message of claimed values carries no commitment. -/
theorem digestsIn_pinnedMessage (p : Array (Array (Array EF))) :
    digestsIn (pinnedMessage (F := F) (D := D) p) = [] := by
  simp [pinnedMessage, digestsIn, List.filterMap_flatMap, List.filterMap_map]

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_nextMsgPinned_le (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (proof : Proof F EF D (Array (List D)) (Array (List D)))
    (m0 pm mid : RawMsg F EF D) (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (j : ℕ) (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) j) :
    (digestsIn (nextMsgPinned M sys proof m0 pm mid pins j t)).length ≤ pinnedSpongeDigCap B j := by
  match j with
  | 0 => exact hm0
  | 1 => simp [nextMsgPinned, hpm, pinnedSpongeDigCap]
  | 2 => simp [nextMsgPinned, digestsIn, pinnedSpongeDigCap, starkSpongeDigCap]
  | 3 =>
    have hnil := digestsIn_base_nil hmid
    simp only [digestsIn] at hnil
    simp [nextMsgPinned, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map,
      hnil, pinnedSpongeDigCap, starkSpongeDigCap]
  | 4 => simp [nextMsgPinned, digestsIn, pinnedSpongeDigCap, starkSpongeDigCap]
  | 5 => simp [nextMsgPinned, digestsIn, List.filterMap_map, pinnedSpongeDigCap,
      starkSpongeDigCap]
  | k + 6 =>
    have h := digestsIn_messages_le_oneP sys.fri
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) #[] #[] #[]
      proof.openingProof k
    simpa [nextMsgPinned, pinnedSpongeDigCap, starkSpongeDigCap] using h

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **The logical chain of a shard of the pinned verifier, in state `P`.** Some pair
`(msgs, chals)` in state `P` has at least three rounds, its first message is `m0` read with the
committed rows of the log `l` under the digests of `m0`, its second message is `pm`, and its first
three challenges are `z`, `β`, `γ`. -/
def PinnedTranscript (P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (m0 pm : RawMsg F EF D) (l : Log (STAnsSponge F EF D K fslots slots width)) (z β γ : K) :
    Prop :=
  ∃ (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)),
    P msgs chals ∧ 3 ≤ msgs.length ∧ 3 ≤ chals.length ∧ rawAt msgs 0 = m0 ∧ rawAt msgs 1 = pm ∧
      comAt msgs 0 = (fun root => if root ∈ digestsIn m0 then spongeCommittedRow l root
        else fun _ _ _ => none) ∧
      tFieldAt chals 0 = z ∧ tFieldAt chals 1 = β ∧ tFieldAt chals 2 = γ

/-- **Johnson-regime deterministic pruned sponge shard soundness under pinning.** In a good log
for a state function `P` implying the pinned state function, an accepted shard of the pinned
verifier, whose computation in the experiment ran in a prefix of the log, has, for every active
circuit, a tuple of its Johnson ball under the committed rows of the log that takes the claimed
values at `z₀` and satisfies every constraint; its trace domains exist in the field; and its
logical chain is in state `P` (`PinnedTranscript`). -/
theorem shard_goodPinnedPrunedSponge (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedPinnedL M sys V θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedPrunedSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    (β γ acc z0 : EF) {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (.ext γ :: (mid ++ secondMessage pproof))]? = some hdr)
    (hy : (pinsOf sys pre pm).getD (V.shard (.ext γ :: (mid ++ secondMessage pproof))) #[] = pins)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid
        pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid
        pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 1).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid
        pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor (fun j => nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgPinned M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      PinnedTranscript P m0 pm l (M.ext.toModel z0) (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_checkPinned M sys hfixed (spongeToFS s₀ f) pproof m0 pm mid pins hshape hpins β γ acc
      z0 s hz0 hγ hs hcheck
  have hnextEq := withPaths_nextMsgPinned (fslots := fslots) (slots := slots) (width := width)
    M sys pproof m0 pm mid pins inPaths comPaths
  set proofU := pproof.withPaths inPaths comPaths
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set PP := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set rMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  set fFS := spongeToFS s₀ f
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width)
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms := fun j => next j (fsTranscriptA fFS next j)
  have hP_rounds : PP.rounds ≤ TwoAdicOps.twoAdicity (F := F) := PP.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (PP.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  unfold shardCompPinnedPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgPinned_le M sys B _ m0 pm mid pins hm0 hpm hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := hrestOut.prefix.trans (hver.prefix.trans hl₁)
    have hl'' : l'' <+: l := hver.prefix.trans hl₁
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'')
    obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
      outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_mapHashToSponge, htl_eq, hrestRun _ (hasherOf_spongeToFS s₀ f).symm] at h1
      exact h1.symm
    subst hoptEq
    dsimp only at hver
    -- The logical chain.
    have hdl := doomedL_of_goodLogSponge hgood hnil (hsc_le.trans hr_le) (hsup.of_prefix hl'l)
    rw [hcol_sc] at hdl
    dsimp only at hdl
    set msgsF : List (IMsg F EF D K) := t.msgs.map fun m =>
      (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
    have hlenF : msgsF.length = 5 + (PP.rounds + 2) := by
      simp only [msgsF, List.length_map, Transcript.length_msgs]
      rfl
    have hrawF : ∀ j < msgsF.length, rawAt msgsF j = ms j := fun j hj => by
      have hj' : j < 5 + (PP.rounds + 2) := hlenF ▸ hj
      simp only [rawAt, msgsF, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
    have hcomF : ∀ j < msgsF.length, comAt msgsF j =
        (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root
          else fun _ _ _ => none) := fun j hj => by
      have hj' : j < 5 + (PP.rounds + 2) := hlenF ▸ hj
      simp only [comAt, msgsF, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
    have hansF : ∀ j < msgsF.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
      rw [htl_eq]
      exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlenF ▸ hj)
    have hfieldF : ∀ j < msgsF.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field :=
      fun j hj => congrArg UTensorAns.field (hansF j hj)
    have hlast := tLastField_fsTranscriptA_S fFS next
    obtain ⟨hpref, hshard⟩ := hP _ _ hdl
    have hz0t : rep M (tFieldAt (chalsOf t) 0) = z0 := by
      rw [hfieldF 0 (by omega), hz0]; rfl
    have hy1 : rawAt msgsF 1 = pm := hrawF 1 (by omega)
    rw [hz0t, hy1] at hshard
    -- The messages of the chain.
    have h3 : ms 3 = .ext γ :: (mid ++ secondMessage proofU) := by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 3))) ::
        (mid ++ secondMessage (pproof.withPaths #[] #[])) = _
      rw [hlast 2, hγ]; rfl
    have h5 : ms 5 = (claimValues (openingClaimsPinned sys proofU
        (Function.surjInv M.surj (answer fFS ms 4).field) z0 pins)).toList.map .ext := by
      show List.map Observation.ext (claimValues (openingClaimsPinned sys
        (pproof.withPaths #[] #[]) (rep M (tLastField (fsTranscriptA fFS next 5)))
        (rep M (tFieldAt (chalsOf (fsTranscriptA fFS next 5)) 0)) pins)).toList = _
      have hz5 : rep M (tFieldAt (chalsOf (fsTranscriptA fFS next 5)) 0) = z0 := by
        rw [hz0]; show rep M (tAnsAt _ 0).field = _
        rw [tAnsAt_chalsOf_fsTranscriptA_S fFS next (show 0 < 5 by omega)]; rfl
      rw [hlast 4, hz5]; rfl
    have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
      fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
    have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l :=
      committedRow_projHashLog l
    have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
      committedRow_projHashLog l₁
    have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
    have hl'₁ : l' <+: l₁ := hrestOut.prefix.trans hver.prefix
    obtain ⟨act, stage1, logs, claims⟩ := hdr
    dsimp only at hactive hstage1 hlogs hacc
    subst hactive hstage1 hlogs
    have hres := shard_goodPinned_of_doomedL M sys V θ B hfixed hheightOk hθρ hθ1
      (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
      (hasherOf_spongeToFS s₀ f).symm proofU m0 mid hmid hdec hpre
      (ms := ms) (claims := claims) (by rw [h3]; exact hhdr) (y := pm) (by rw [h3]; exact hy)
      hpins (shape := shape) rfl htwo rfl (msgs := shiftP msgsF) (chals := (chalsOf t).drop 1)
      (by
        rw [length_shiftP (by omega), hlenF]
        show 5 + (PP.rounds + 2) - 1 = 4 + (PP.rounds + 2)
        omega)
      (by rw [rawAt_shiftP_zero]; exact hrawF 0 (by omega))
      (fun j hj => by
        rw [rawAt_shiftP_succ]
        exact hrawF (j + 2) (by rw [length_shiftP (by omega)] at hj; omega))
      (fun j hj => by
        rw [tAnsAt_drop_one]
        exact hansF (j + 1) (by rw [length_shiftP (by omega)] at hj; omega))
      hshard
      (fun root hroot => by
        rw [comAt_shiftP_zero, hcomF 0 (by omega), hcom_proj]
        have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
        exact ite_eq_left hmem)
      (by
        rw [comAt_shiftP_succ, hcomF 3 (by omega), hcom_proj]
        have hnil := digestsIn_base_nil hmid
        simp only [digestsIn] at hnil
        have hmem : proofU.stage2Commit ∈ digestsIn (ms 3) := by
          simp [h3, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
        exact ite_eq_left hmem)
      (by
        rw [comAt_shiftP_succ, hcomF 4 (by omega), hcom_proj]
        have hmem : proofU.quotientCommit ∈ digestsIn (ms 4) := by
          show pproof.quotientCommit ∈ digestsIn [.digest pproof.quotientCommit]
          simp [digestsIn]
        exact ite_eq_left hmem)
      (fun k hk => by
        have hkP : k < PP.rounds := hk
        have hj : 5 + (k + 1) < msgsF.length := by omega
        have hms : ms (5 + (k + 1)) =
            messages sys.fri shape #[] #[] #[] proofU.openingProof (k + 1) := by
          rw [show 5 + (k + 1) = k + 6 by omega]; rfl
        have hlt : k < numRounds sys.fri shape := hk
        have hmem_dig : proofU.openingProof.commitPhaseCommits.getD k default ∈
            digestsIn (ms (5 + (k + 1))) := by
          rw [hms, messages, ite_eq_right (Nat.succ_ne_zero k),
            ite_eq_left (Nat.succ_le_of_lt hlt), Nat.add_sub_cancel]
          simp [digestsIn]
        have hmem_msg : ms (5 + (k + 1)) ∈ t.msgs := by
          rw [htl_eq]
          exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlenF ▸ hj))
        have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
            (proofU.openingProof.commitPhaseCommits.getD k default) :=
          (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega, comAt_shiftP_succ,
          show 4 + k + 2 = 5 + (k + 1) by omega, hcomF _ hj, hcom_proj₁]
        dsimp only
        rw [ite_eq_left hmem_dig]
        exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
      hshape β γ acc s (ζ := Function.surjInv M.surj (answer fFS ms 4).field) hβ hγ rfl rfl h3 rfl h5
      (fun j => by rw [Nat.add_comm 6 j]; rfl) hs hacc hcheckUnp
      (rT := tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 5))
      (bF := fun i => if i < PP.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
      (idx := fun k => (tAnsAt (chalsOf t) (6 + PP.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) PP.n)
      (congrArg (tensorChalOfAns _ _) (hansF 5 (by omega)))
      (fun i => ite_congr rfl (fun hi => have hiP : i < PP.rounds := hi;
        hfieldF (6 + i) (by omega)) fun _ => rfl)
      (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
        (hansF (6 + PP.rounds) (by omega)))
      (by
        have hv := outcome_projHashLog hver
        have hζt : rep M (tFieldAt (chalsOf t) 4) = Function.surjInv M.surj (answer fFS ms 4).field := by
          rw [hfieldF 4 (by omega)]; rfl
        rw [hζt, hz0t] at hv
        exact hv)
    rw [hcom_proj] at hres
    refine ⟨hres, (logMaxHeight_starkShapePinned sys M.extData.d sys.fri.logBlowup _ _).symm ▸ htwo,
      msgsF, chalsOf t, hdl, by omega, by rw [length_chalsOfT]; omega, hrawF 0 (by omega),
      hrawF 1 (by omega), hcomF 0 (by omega),
      ?_, ?_, ?_⟩
    · rw [hfieldF 0 (by omega), hz0]
      exact (Function.surjInv_eq M.surj _).symm
    · rw [hfieldF 1 (by omega), hβ]
      exact (Function.surjInv_eq M.surj _).symm
    · rw [hfieldF 2 (by omega), hγ]
      exact (Function.surjInv_eq M.surj _).symm

end ShardSponge

/-! ## The batch -/

section Batch

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The pinned lookup state reads the committed rows under the commitments to the main traces
of the headers and to the fixed traces only.** -/
theorem pinnedDoomed_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {com com' : Compiled.Committed K D} {pre : BatchPreamble F D}
    (h1 : ∀ hdr ∈ pre.headers, com hdr.stage1Commit = com' hdr.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    (y : ℕ → ℕ × ℕ → ℕ → K) (zs : List K) :
    PinnedDoomed M sys com θ pre y zs ↔ PinnedDoomed M sys com' θ pre y zs := by
  have hpf : ∀ z, PinFailBatch M sys com θ pre z ↔ PinFailBatch M sys com' θ pre z := fun z =>
    exists_congr fun q => and_congr_right fun hq => by
      have hb := fun {v} => inBall1_congr (M := M) (sys := sys) (θ := θ) (p := q.2.2)
        (active := q.2.1.active) (logDegrees := q.2.1.logDegrees)
        (h1 _ (header_mem_of_mem_shardPairs hq).1) h3 (v := v)
      unfold PinFail1
      exact exists_congr fun s => exists_congr fun t => and_congr hb (and_congr_left' hb)
  have hsel : ∀ sel, SelInBall1 M sys com θ pre sel ↔ SelInBall1 M sys com' θ pre sel :=
    fun sel => forall₂_congr fun q hq =>
      inBall1_congr (h1 _ (header_mem_of_mem_shardPairs hq).1) h3
  have hβ : ∀ z b, PinBetaFail M sys com θ pre z y b ↔ PinBetaFail M sys com' θ pre z y b :=
    fun z b => exists_congr fun sel => and_congr_left' (hsel sel)
  have hγ : ∀ z b c, PinGammaFail M sys com θ pre z y b c ↔ PinGammaFail M sys com' θ pre z y b c :=
    fun z b c => exists_congr fun sel => and_congr_left' (hsel sel)
  rcases zs with _ | ⟨z, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact Iff.rfl
  · exact not_congr (hpf z)
  · exact and_congr (not_congr (hpf z)) (not_congr (hβ z b))
  · exact and_congr (not_congr (hpf z)) (and_congr (not_congr (hβ z b)) (not_congr (hγ z b c)))

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The message of claimed values is not empty** when some header has an active circuit and
every circuit has a main column. -/
theorem pinnedMessage_ne_nil {sys : System F D} {pre : BatchPreamble F D}
    {p : Array (Array (Array EF))} (h : pinsOk sys pre p = true) {hdr : ShardHeader F D}
    (hh : hdr ∈ pre.headers) (hact : hdr.active.size = sys.circuits.size)
    (hne : activeIndices hdr.active ≠ [])
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth) :
    pinnedMessage (F := F) (D := D) p ≠ [] := by
  have hlen : (pinnedMessage (F := F) (D := D) p).length = ((pinShape p).map List.sum).sum := by
    simp [pinnedMessage, pinShape, List.length_flatMap, List.map_map, Function.comp_def]
  rw [pinShape_of_pinsOk h] at hlen
  obtain ⟨ci, rest, hcr⟩ := List.exists_cons_of_ne_nil hne
  have hci : (ci, 0) ∈ (activeIndices hdr.active).zipIdx := by
    rw [hcr, List.zipIdx_cons]; exact List.mem_cons_self
  have hmem := getD_mem_circuitsJ hact.le hci
  have hpos : 0 < pinnedWidth sys ci := by
    unfold pinnedWidth
    have := hmainW _ hmem
    dsimp only at this
    omega
  have hrow : 0 < ((activeIndices hdr.active).map (pinnedWidth sys)).sum := by
    rw [hcr, List.map_cons, List.sum_cons]; omega
  have hin : ((activeIndices hdr.active).map (pinnedWidth sys)).sum ∈
      (pinLayout sys pre).map List.sum := by
    unfold pinLayout
    rw [List.map_map]
    exact List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩
  have hle := List.le_sum_of_mem hin
  intro h0
  rw [h0, List.length_nil] at hlen
  omega

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **Constraints, pinning and balance with one witness per pair, deterministic (pruned pinned
batch, binary arity).** For a system whose circuits have plain lookups and a main column each,
characteristic not two, any number of circuits and shards: in a good log for the state function
of the pinned verifier, an accepted pinned batch within the bounds, whose experiment ran in the
log, has one tuple per pair, in its Johnson ball, satisfying every constraint of its circuit and
taking at `z₀` the values the verifier absorbed, whose messages over the whole batch are
balanced. -/
theorem verifyBatchPinnedPrunedSpongeJ_good
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedPinnedL M sys (batchVariant sys B N) θ B) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B (batchFirstMessage sys a.batch.preamble)
      (pinnedMessage a.pinned) a.pinned (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys f a = true) (hcov : BatchCoveredPinned B a) :
    ¬ BatchViolatesPinnedJ s₀ M sys θ l f a := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D := batchFirstMessage sys pre
  set pm : RawMsg F EF D := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchTensorPinned, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  -- The checks of each shard.
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned false (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk hproof
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  -- The claimed values.
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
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
    exact pinnedMessage_ne_nil hpinsAll (Array.getElem_mem h0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  -- One shard.
  have hone : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (pinVals M (a.pinned.getD i #[]))) θ (M.baseRows (spongeCommittedRow l))
          proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2)
          (M.ext.toModel (claimsAccumulator (pinnedChalsOf s₀ M sys f a).2.1
            (pinnedChalsOf s₀ M sys f a).2.2 hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        PinnedTranscript (sdoomedPinnedL M sys (batchVariant sys B N) θ B) m0 pm l
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards := lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : (batchVariant (EF := EF) sys B N).shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i :=
      batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedPrunedSponge s₀ M sys θ B (batchVariant sys B N) hfixed hheightOk hθρ
      hθ1 (fun _ _ h => h) sdoomedPinnedL_nil hgood hf proof m0 pm [observeNat i]
      (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1 _
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 (hdr := hdr)
      (by rw [hshardIdx]; exact hh)
      (by rw [hshardIdx, pinsOf_pinnedMessage hpinsAll]) hpinsP hactive hstage1 hlogs
      (by
        rw [hdigs, ← hstage1]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), rfl⟩))
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ hz hβ hγ hs' rfl hcheck
  -- The pinned lookup state, from the chain of the first shard.
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨-, -, msgs, chals, hPm, hml, hcl3, hraw0, hraw1, hcom0, hzf, hβf, hγf⟩ :=
    hone 0 hdr0 proof0 hh0 hproof0
  have htwoPairs : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs⟩ := hparts _ _ _ hh hproof
    obtain ⟨-, htwo, -⟩ := hone _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec) hpre htwoPairs
  rw [hraw1, pinsOf_pinnedMessage hpinsAll] at hpd
  have htake : (chals.take 3).map (·.field) =
      [tFieldAt chals 0, tFieldAt chals 1, tFieldAt chals 2] := by
    match chals, hcl3 with
    | c0 :: c1 :: c2 :: rest, _ => rfl
  rw [htake, hzf, hβf, hγf] at hpd
  have hd : PinnedDoomed M sys (M.baseRows (spongeCommittedRow l)) θ pre (batchPinVals M a.pinned)
      [M.ext.toModel (pinnedChalsOf s₀ M sys f a).1, M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1,
        M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2] := by
    refine (pinnedDoomed_congr (fun hdr hh => ?_) (fun root hroot => ?_) _ _).mp hpd
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩)
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
  exact fun hviol => hviol (exists_balanced_of_pinnedChecks h2 hplain a.pinned hsz
    (fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩)
    hd hmsgs hzero)

/-- **Constraints, pinning and lookup balance in the Johnson regime, for any number of circuits
and shards: incremental-sponge (`c = 3 / 2`) soundness of the pruned pinned batch verifier
`verifyBatchTensorPinned`**, under any tensor-PCS `RbrSound` bound `εpcs` at the pinned shape.
For a system whose circuits have plain lookups and a main column each, characteristic not two,
the probability that the verifier accepts a batch within the bounds for which no choice of one
tuple per pair (shard, active circuit), each in its Johnson ball, satisfying every constraint
and taking at `z₀` the values the verifier absorbed, has balanced lookup messages over the whole
batch is at most `N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above every round error
`roundErrP`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedP M sys v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchPinnedPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPinned B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogPinnedSponge_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentPinnedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchPinnedPrunedSpongeJ_good s₀ M sys θ B hplain h2 hfixed hheightOk hN hcast
    hmainW hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

end Batch

end CertiFri.Exec.Stark
