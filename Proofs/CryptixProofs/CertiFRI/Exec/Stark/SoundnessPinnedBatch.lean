import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSpongeMulti

/-!
# Soundness of the pinned batch verifier over the incremental sponge (both arities)

The probability bound for the pinned batch verifier with pruned Merkle paths
(`Cryptix/CertiFRI/Stark/Pinned.lean`, `verifyBatchPinned`), with binary folding
(`verifyBatchTensorPinned`, `multiArity = false`) or variable-arity folding
(`verifyBatchTensorMultiArityPinned`, `multiArity = true`), run against the incremental sponge
oracle (`Exec/Stark/SpongeGoodLogTensor.lean`, `spongeToFS`), in the Johnson regime, for any number
of circuits and shards. One proof covers both arities: the arity enters only through the state of
the opening protocol (`pinPcs`, `Exec/Stark/StatePinnedMulti.lean`), the computation of the
experiment for one shard (`shardCompPinnedSponge`) and the deterministic theorem for one shard
(`shard_goodPinnedSponge`), each a choice between the binary and the variable-arity one.

## The experiment

The adversary outputs a pinned batch proof; for every shard, the experiment derives the chain of
the shard (`nextMsgPinned`: the shared rounds `z₀`, `β`, `γ`, then the rounds of the shard),
restores the pruned Merkle paths of its opening proof and runs the compiled verifier of the
opening protocol of the pinned shape (`shardCompPinnedSponge`). Its queries are counted in
`shardQueriesPinnedSponge`, for either arity.

## Coverage

`BatchCoveredPinned`: the batch is within the size bounds (`BatchCoveredPruned`) and its headers
within the row budgets (`RowBudgetOk`): the trace heights of the pairs (shard, active circuit)
sum to at most `B.rows`, and times the number of lookups of the circuit to at most
`B.lookupRows`.

## The event

`BatchViolatesPinnedJ`: no choice of one tuple per pair (shard, active circuit), each in its
circuit's Johnson ball under the committed rows of the log and satisfying every constraint, whose
stage-1 projections take the values the verifier absorbed at `z₀` (`SelPinned`), has balanced
lookup messages over the whole batch (`batchItemsJ`).

## Main results

* `verifyBatchPinnedPrunedSpongeJ_good`: deterministic soundness of an accepted batch in a good
  log: the event fails.
* `soundness_verifyBatchPinnedPrunedSpongeJ`: **the probability bound**
  `N' * εmax + 3 * N' ^ 2 / (2 * |D|)`, `N' = Q + B.shards * shardQueriesPinnedSponge`, for
  `εmax` above every round error `roundErrP`, under the PCS hypothesis `PinnedPcsRbr` of the
  arity, for batches within the size bounds and the row budgets (`BatchCoveredPinned`). The
  rounds `z₀`, `β`, `γ` cost `C(L, 2) * rows / |K|`, `2 * rowItemBound / |K|` and
  `2 * rowItemBound * lenBound / |K|`: constants of the bounds, so that `εmax` is uniform,
  although the trace heights they bound are the adversary's, fixed in the headers before `z₀`.
* `soundness_verifyBatchTensorPinnedPrunedSpongeJ`,
  `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ`: the same for each arity, with the
  PCS hypothesis spelled out.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The experiment -/

section Comp

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (B : Bounds)

/-- **The oracle queries of verifying one pruned shard of the pinned verifier with the flag
`multiArity` on a sponge oracle**: `shardCompPinnedBinSponge` or `shardCompPinnedMultiSponge`. -/
noncomputable def shardCompPinnedSponge (multiArity : Bool)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) : OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  bif multiArity then shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins
  else shardCompPinnedBinSponge s₀ M sys B pproof m0 pm mid pins

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardCompPinnedSponge (multiArity : Bool)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF)) :
    (shardCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B multiArity pproof m0 pm mid pins).QueryBound
      (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  cases multiArity
  · exact queryBound_shardCompPinnedBinSponge s₀ M sys B pproof m0 pm mid pins
  · exact queryBound_shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins

/-- A pinned batch proof with pruned Merkle paths. -/
abbrev PAttemptPruned (F EF D : Type) : Type :=
  PinnedBatchProof F EF D (PrunedPaths D) (PrunedPaths D)

/-- **`verifyBatchPinned multiArity` with `prunedMmcs` against an incremental sponge oracle
`f`**: `verifyBatchTensorPinned` without `multiArity`, `verifyBatchTensorMultiArityPinned` with
it. -/
noncomputable def batchPinnedPrunedSpongeAccepts (multiArity : Bool)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : PAttemptPruned F EF D) : Bool :=
  verifyBatchPinned multiArity
    (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
    (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
    (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) UStateTensor.init sys a

/-- `batchPinnedPrunedSpongeAccepts`, with the shape check `shapeOkWith qlog`. -/
noncomputable def batchPinnedPrunedSpongeAcceptsWith (qlog : Circuit F → ℕ) (s₀ : D)
    (M : StarkModel F EF K) (sys : System F D) (multiArity : Bool)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : PAttemptPruned F EF D) : Bool :=
  verifyBatchPinnedWith qlog multiArity
    (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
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

/-- **The coverage bounds of a pinned batch**: those of its batch proof, and the row budgets of
its preamble, which the pinned byte-level verifier checks on the headers before verifying the
batch (`Admissible.rowBudgetOk`). -/
structure BatchCoveredPinned (a : PAttemptPruned F EF D) : Prop where
  /-- The size bounds. -/
  covered : BatchCoveredPruned B a.batch
  /-- The row budgets. -/
  rows : RowBudgetOk sys B a.batch.preamble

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
noncomputable def shardsCompPinnedSponge (multiArity : Bool) (m0 pm : RawMsg F EF D)
    (pinned : Array (Array (Array EF))) :
    List (Proof F EF D (PrunedPaths D) (PrunedPaths D)) → ℕ →
      OracleComp (STAnsSponge F EF D K fslots slots width) Bool
  | [], _ => .pure true
  | pproof :: rest, i =>
    (shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm [observeNat i]
      (pinned.getD i #[])).bind
      fun b => (shardsCompPinnedSponge multiArity m0 pm pinned rest (i + 1)).bind fun b' =>
        .pure (b && b')

/-- **The experiment of the pinned batch verifier with the flag `multiArity`**: the adversary,
then the verification of every shard within the bounds. -/
noncomputable def batchExperimentPinnedSponge (multiArity : Bool) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → PAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardsCompPinnedSponge s₀ M sys B multiArity (batchFirstMessage sys (attempt a).batch.preamble)
      (pinnedMessage (attempt a).pinned) (attempt a).pinned
      ((attempt a).batch.proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompPinnedSponge (multiArity : Bool) (m0 pm : RawMsg F EF D)
    (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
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
theorem queryBound_batchExperimentPinnedSponge (multiArity : Bool) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PAttemptPruned F EF D) :
    (batchExperimentPinnedSponge s₀ M sys B multiArity adv attempt).QueryBound
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).bind fun _ => queryBound_pure _ 0

theorem outcome_shardsCompPinnedSponge (multiArity : Bool) (m0 pm : RawMsg F EF D)
    (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity m0 pm pinned proofs i₀) l b l')
    (k : ℕ) {pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm [observeNat (i₀ + k)]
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

/-! ## One shard, either arity -/

section ShardSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- `shard_goodPinnedSponge`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodPinnedSpongeWith {qlog : Circuit F → ℕ}
    (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity) (V : Variant F EF D)
    (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals →
      sdoomedPinnedLWith qlog M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm mid pins) l₀ b l₁)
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
    (hshape : Stark.shapeOkWith qlog sys pproof = true) (s : UStateTensor F EF D)
    (hz0 : z0 = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[])
        m0 pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[])
        m0 pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 1).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[])
        m0 pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid
      pins j (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesPinned multiArity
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
  cases multiArity
  · exact shard_goodPinnedBinSpongeWith (qlog := qlog) s₀ M sys θ B V hfixed hheightOk hθρ hθ1 hP hnil hgood hf pproof
      m0 pm mid pins hm0 hpm hmid hout hl₁ hdec hpre β γ acc z0 hhdr hy hpins hactive hstage1 hlogs
      hdig hdigFixed hshape s hz0 hβ hγ hs hacc hcheck
  · exact shard_goodPinnedMultiSpongeWith (qlog := qlog) s₀ M sys θ B (hcap rfl) V hfixed hheightOk hθρ hθ1 hP hnil
      hgood hf pproof m0 pm mid pins hm0 hpm hmid hout hl₁ hdec hpre β γ acc z0 hhdr hy hpins
      hactive hstage1 hlogs hdig hdigFixed hshape s hz0 hβ hγ hs hacc hcheck

/-- **Johnson-regime deterministic pruned sponge shard soundness under pinning, either arity**:
`shard_goodPinnedBinSponge` without `multiArity`, `shard_goodPinnedMultiSponge` with it (which
needs `0 < sys.fri.maxLogArity`). -/
theorem shard_goodPinnedSponge (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity) (V : Variant F EF D)
    (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 pm mid : RawMsg F EF D)
    (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm mid pins) l₀ b l₁)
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
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[])
        m0 pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[])
        m0 pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 1).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[])
        m0 pm mid pins j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid
      pins j (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) s 3
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesPinned multiArity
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
      PinnedTranscript P m0 pm l (M.ext.toModel z0) (M.ext.toModel β) (M.ext.toModel γ) :=
  shard_goodPinnedSpongeWith (qlog := Stark.quotientLog) (multiArity := multiArity) (hcap := hcap)
    (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hθρ := hθρ) (hθ1 := hθ1) (hP := hP)
    (hnil := hnil) (hgood := hgood) (hf := hf) (pproof := pproof) (m0 := m0) (pm := pm) (mid := mid)
    (pins := pins) (hm0 := hm0) (hpm := hpm) (hmid := hmid) (hout := hout) (hl₁ := hl₁)
    (hdec := hdec) (hpre := hpre) (β := β) (γ := γ) (acc := acc) (z0 := z0) (hhdr := hhdr)
    (hy := hy) (hpins := hpins) (hactive := hactive) (hstage1 := hstage1) (hlogs := hlogs)
    (hdig := hdig) (hdigFixed := hdigFixed) (hshape := hshape) (s := s) (hz0 := hz0) (hβ := hβ)
    (hγ := hγ) (hs := hs) (hacc := hacc) (hcheck := hcheck)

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

/-- `verifyBatchPinnedPrunedSpongeJ_good`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchPinnedPrunedSpongeJ_goodWith {qlog : Circuit F → ℕ}
    (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedLWith qlog M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ)) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) :
    ¬ BatchViolatesPinnedJ s₀ M sys θ l f a := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D := batchFirstMessage sys pre
  set pm : RawMsg F EF D := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAcceptsWith, verifyBatchPinnedWith,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  -- The checks of each shard.
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinnedWith qlog multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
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
      Stark.shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk hproof
    exact headerOk_of_shardOkSWith (qlog := qlog) sys B hshape' hactive' hlogs' (hcov.covered.claims h hh).1
      (hcov.covered.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  -- The claimed values.
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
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
        PinnedTranscript
        (sdoomedPinnedLWith qlog M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ))
          m0 pm l
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : (batchVariant (EF := EF) sys B N).shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i :=
      batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedSpongeWith (qlog := qlog) s₀ M sys θ B multiArity hcap (batchVariant sys B N) hfixed
      hheightOk hθρ hθ1 (fun _ _ h => h) (sdoomedPinnedL_nilWith (qlog := qlog)) hgood hf proof m0 pm [observeNat i]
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
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec) hpre hcov.rows htwoPairs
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
  exact fun hviol => hviol (exists_balanced_of_pinnedChecksWith (qlog := qlog) h2 hplain a.pinned hsz
    (fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩)
    hd hmsgs hzero)

/-- **Constraints, pinning and balance with one witness per pair, deterministic (pruned pinned
batch, either arity).** For a system whose circuits have plain lookups and a main column each,
characteristic not two, any number of circuits and shards: in a good log for the state function
of the pinned verifier, an accepted pinned batch within the bounds, whose experiment ran in the
log, has one tuple per pair, in its Johnson ball, satisfying every constraint of its circuit and
taking at `z₀` the values the verifier absorbed, whose messages over the whole batch are
balanced. -/
theorem verifyBatchPinnedPrunedSpongeJ_good (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ)) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) :
    ¬ BatchViolatesPinnedJ s₀ M sys θ l f a :=
  verifyBatchPinnedPrunedSpongeJ_goodWith (qlog := Stark.quotientLog) (multiArity := multiArity)
    (hcap := hcap) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk)
    (hN := hN) (hcast := hcast) (hmainW := hmainW) (hθρ := hθρ) (hθ1 := hθ1) (hgood := hgood)
    (hf := hf) (a := a) (hout := hout) (hacc := hacc) (hcov := hcov)

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The variable-arity PCS hypothesis gives `0 < sys.fri.maxLogArity`. -/
theorem PinnedPcsRbr.hcap [Fintype K] {multiArity : Bool} {θ εpcs : ℝ}
    (h : PinnedPcsRbr multiArity M sys θ εpcs) :
    multiArity = true → 0 < sys.fri.maxLogArity := by
  rintro rfl
  exact h.1

/-- `soundness_verifyBatchPinnedPrunedSpongeJ`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJWith {qlog : Circuit F → ℕ}
    [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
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
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B multiArity adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogPinnedSponge_leWith (qlog := qlog) (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ (Pd := pinPcs multiArity M sys θ)
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots
      (pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery hpcs) hε h0
      (queryBound_batchExperimentPinnedSponge s₀ M sys B multiArity hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchPinnedPrunedSpongeJ_goodWith (qlog := qlog) s₀ M sys θ B multiArity hpcs.hcap hplain h2 hfixed
    hheightOk hN hcast hmainW hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

/-- **Constraints, pinning and lookup balance in the Johnson regime, for any number of circuits
and shards: incremental-sponge (`c = 3 / 2`) soundness of the pruned pinned batch verifier
`verifyBatchPinned multiArity`, either arity**, under the PCS hypothesis `PinnedPcsRbr` of the
arity (a tensor-PCS `RbrSound` bound `εpcs` at the pinned shape, binary or with the variable-arity
schedule of the pinned shape). For a system whose circuits have plain lookups and a main column
each, characteristic not two, the probability that the verifier accepts a batch within the bounds
for which no choice of one tuple per pair (shard, active circuit), each in its Johnson ball,
satisfying every constraint and taking at `z₀` the values the verifier absorbed, has balanced
lookup messages over the whole batch is at most `N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax`
above every round error `roundErrP`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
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
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B multiArity adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchPinnedPrunedSpongeJWith (qlog := Stark.quotientLog)
    (multiArity := multiArity) (hplain := hplain) (h2 := h2) (hmainW := hmainW) (hfixed := hfixed)
    (hheightOk := hheightOk) (hN := hN) (hcast := hcast) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap)
    (hL := hL) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit)
    (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hadv := hadv)
    (attempt := attempt) ..

/-- `soundness_verifyBatchTensorPinnedPrunedSpongeJ`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchTensorPinnedPrunedSpongeJWith {qlog : Circuit F → ℕ}
    [Fintype K] [Fintype D] [Nonempty D]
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
          batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys false f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchPinnedPrunedSpongeJWith (qlog := qlog) s₀ M sys θ B false hplain h2 hmainW hfixed hheightOk
    hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hadv attempt

/-- **`soundness_verifyBatchPinnedPrunedSpongeJ` for the binary pinned verifier
`verifyBatchTensorPinned`**, with the tensor-PCS `RbrSound` bound at the pinned shape of every
supported shard. -/
theorem soundness_verifyBatchTensorPinnedPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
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
          batchPinnedPrunedSpongeAccepts s₀ M sys false f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B false adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPinnedPrunedSpongeJWith (qlog := Stark.quotientLog) (hplain := hplain)
    (h2 := h2) (hmainW := hmainW) (hfixed := hfixed) (hheightOk := hheightOk) (hN := hN)
    (hcast := hcast) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs)
    (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery)
    (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hadv := hadv) (attempt := attempt) ..

/-- **`soundness_verifyBatchPinnedPrunedSpongeJ` for the variable-arity pinned verifier
`verifyBatchTensorMultiArityPinned`**, with `0 < sys.fri.maxLogArity` and the multi-arity
tensor-PCS `RbrSound` bound at the pinned shape, with its schedule `scheduleOfShape`, of every
supported shard. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ [Fintype K] [Fintype D]
    [Nonempty D] (hcap : 0 < sys.fri.maxLogArity)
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
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchPinnedPrunedSpongeAccepts s₀ M sys true f (attempt out.1) = true ∧
          BatchCoveredPinned sys B (attempt out.1) ∧
          BatchViolatesPinnedJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ M sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyBatchPinnedPrunedSpongeJ s₀ M sys θ B true hplain h2 hmainW hfixed hheightOk
    hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth ⟨hcap, hpcs⟩ hε h0 hadv
    attempt

end Batch

end Cryptix.CertiFRI.Exec.Stark
