import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZkClosed

/-!
# Ideal-model soundness of the hiding single-proof verifier

Single-proof counterparts of the hiding batch theorems of `Exec/Stark/SoundnessBatchZk.lean` and
`Exec/Stark/SoundnessTensorJohnsonLogupZk.lean`: the multi-arity hiding verifier of one proof,
`Stark.verifyTensorMultiArityZk` (multi-stark's `verify_multiple_claims` under `v6-zk`), with
salted pruned openings against an incremental sponge, constraints for any number of active
circuits, and constraints with lookup balance.

## The single proof as a shard

A single proof is checked by the same shard machinery as one shard of a batch; only the start
and the end of its transcript differ:

* the first message is `firstMessage sys proof claims` (circuit sizes, bitmap, fixed-trace
  commitment, stage-1 commitment, heights, claims) instead of `batchFirstMessage`; it is decoded
  by `singleVariant sys B`, which reads it as the preamble of one header and no messages
  (`SAttemptPrunedZk.preamble`), and its chain is about shard `0`;
* nothing is absorbed between `γ` and the second message (`mid = []`), where a batch absorbs
  the position of the shard;
* the final lookup check is `residual proof = 0`; with no messages this is the batch check of a
  batch of one shard (messages accumulator `0`).

The chain of the shard (`shardCompTensorMultiPrunedSpongeZk … proof (firstMessage …) []`), the
state functions (`sdoomedTensorMultiJMZkU`, `sdoomedTensorMultiJ1LZkU`), their bad-log bounds,
the plug points (`GoodOfDoomedZk`, `FailCongrZk`), the shard lemma
`shard_goodTensorMultiPrunedSpongeJZk` and the unpruning `unpruneZk` are those of the batch, at
the variant `singleVariant`. The single experiment is `experimentTensorMultiStarkPrunedSpongeZk`
(`Exec/Stark/HidingSponge.lean`), with `Q + shardQueriesPrunedSponge` queries.

## Main definitions

* `singleHeaderZk`, `singleLookupZk`: the header a single proof and its claims describe, and its
  lookup challenges.
* `SingleCoveredZk`: one shard is allowed, and the claims are within the bounds.
* `SingleViolatesTensorPrunedSpongeJZk`: the active circuits of the proof have no member of their
  joint Johnson ball satisfying their constraints (`CFailJMZk`).
* `SingleViolatesOrUnbalancedJ1Zk`, `SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk`: no tuple of
  the hiding ball of the proof satisfies the constraints (`tupleOkZk`) with balanced lookup
  messages.

## Main results

* `single_checks_of_acceptsZk`: what the hiding single-proof verifier checks.
* `verifyTensorMultiArityPrunedSpongeJZk_good`, `verifyTensorMultiArityPrunedSpongeJ1Zk_good`:
  deterministic soundness in a good log.
* `soundness_verifyTensorMultiArityPrunedSpongeJZk_closed`: constraints, any number of circuits
  and active circuits.
* `soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed`: constraints and lookup balance, any
  number of circuits and active circuits.

Both are bounded by `N · εmax + 3 N ^ 2 / (2 |D|)`, `N = Q + shardQueriesPrunedSponge sys B
twoAdicity`, the bound of the batch theorems at `B.shards = 1`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## 1. The checks of a single proof -/

section SingleZk

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- The header a hiding single proof and its claims describe: the bitmap, the stage-1 commitment
and the heights of the proof, and the claims. The preamble of the attempt is this header and no
messages. -/
def singleHeaderZk (a : SAttemptPrunedZk F EF D S) : ShardHeader F D :=
  ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩

/-- The lookup challenges of a hiding single proof against the oracle `f`: squeezed after the
first message `firstMessage sys proof claims`. -/
noncomputable def singleLookupZk (f : ∀ x, STAns F EF D K fslots slots width x)
    (a : SAttemptPrunedZk F EF D S) : EF × EF :=
  ((lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims))).1,
    (lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims))).2.1)

/-- A hiding single proof is within the bounds `B`: one shard is allowed, and its claims are
within the bounds (the preamble of one header it describes is within the bounds). -/
structure SingleCoveredZk (a : SAttemptPrunedZk F EF D S) : Prop where
  shards : 1 ≤ B.shards
  claims : a.claims.size ≤ B.claims
  claim_len : ∀ c ∈ a.claims, c.size ≤ B.len

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **What the hiding single-proof verifier checks**: the shape check, the vanishing of the
lookup sum leaving the last active circuit, the claims accumulator, and the check after the
lookup challenges at the state of the single-proof transcript after `γ`. -/
theorem single_checks_of_acceptsZk {f : ∀ x, STAns F EF D K fslots slots width x}
    {a : SAttemptPrunedZk F EF D S}
    (hacc : verifyTensorMultiArityPrunedAcceptsZk M sys prm ι f a = true) :
    shapeOkZk prm sys a.proof = true ∧ (Stark.residual a.proof == 0) = true ∧
      (claimsAccumulator (singleLookupZk M sys f a).1 (singleLookupZk M sys f a).2
        a.claims).1 = true ∧
      checkAfterChallengesTensorMultiArityZk
        (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf f))))
        (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf f))))
        (uChallengerTensor f M.toFieldModel) sys a.proof
        (lookupChallenges (uChallengerTensor f M.toFieldModel)
          ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
            (firstMessage sys a.proof a.claims))).2.2
        (singleLookupZk M sys f a).1 (singleLookupZk M sys f a).2
        (claimsAccumulator (singleLookupZk M sys f a).1 (singleLookupZk M sys f a).2
          a.claims).2 = true := by
  simp only [verifyTensorMultiArityPrunedAcceptsZk, Stark.verifyTensorMultiArityZk,
    Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, hres⟩, hclaims, hcheck⟩ := hacc
  exact ⟨hshape, hres, hclaims, hcheck⟩

/-! ## 2. Constraints -/

/-- **The hiding single proof violates its constraints**: with its lookup challenges, its
commitments and its accumulators, it fails `CFailJMZk`: its active circuits have no member of
their joint Johnson ball satisfying their constraints (the masked check when more than one
circuit is active), read through `unsaltCom sw (spongeCommittedRow l)`. -/
def SingleViolatesTensorPrunedSpongeJZk (sw : ℕ) (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) :
    Prop :=
  (ShardView.mk (singleHeaderZk a) a.proof.stage2Commit a.proof.quotientCommit
    (claimsAccumulator (singleLookupZk M sys (spongeToFS s₀ f) a).1
      (singleLookupZk M sys (spongeToFS s₀ f) a).2 a.claims).2
    a.proof.intermediateAccumulators
    (M.ext.toModel (singleLookupZk M sys (spongeToFS s₀ f) a).1)
    (M.ext.toModel (singleLookupZk M sys (spongeToFS s₀ f) a).2) 0 0).CFailJMZk
    M sys prm θ (M.baseRows (unsaltCom sw (spongeCommittedRow l)))

/-- **Deterministic soundness of an accepted hiding single proof in a good log**, for any plug
point: the shard of the proof, with its commitments, accumulators and lookup challenges, does not
fail (for some values of the challenges `α, ζ`), read through `unsaltCom sw (spongeCommittedRow l)`;
its trace domains exist in the field, and its logical transcript is in the state `P` of the good
log. The single-proof counterpart of `verifyBatchTensorMultiArityPrunedSpongeJZk_good`: the
first message is `firstMessage`, read by `singleVariant`, and nothing is absorbed after `γ`. -/
theorem verifyTensorMultiArityPrunedSpongeJZk_good {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    {Q : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {Fail : ShardView F EF D K → Compiled.Committed K D → Prop}
    (hgoodQ : GoodOfDoomedZk M sys prm hcap (singleVariant sys B) B Q Fail)
    (hFail : FailCongrZk sys Fail) (hheightOk : sys.HeightOk)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → Q (unsaltMsgs sw msgs) chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (hunp : UnpruneZk s₀ M sys prm ι hcap f)
    (a : SAttemptPrunedZk F EF D S) {l₀ : Log (STAnsSponge F EF D K fslots slots width)}
    {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a = true)
    (hcov : SingleCoveredZk B a) :
    (∃ α ζ : K, ¬ Fail ⟨singleHeaderZk a, a.proof.stage2Commit, a.proof.quotientCommit,
        (claimsAccumulator (singleLookupZk M sys (spongeToFS s₀ f) a).1
          (singleLookupZk M sys (spongeToFS s₀ f) a).2 a.claims).2,
        a.proof.intermediateAccumulators,
        M.ext.toModel (singleLookupZk M sys (spongeToFS s₀ f) a).1,
        M.ext.toModel (singleLookupZk M sys (spongeToFS s₀ f) a).2, α, ζ⟩
      (M.baseRows (unsaltCom sw (spongeCommittedRow l)))) ∧
      logMaxHeight sys.fri.logBlowup
          (hidingShape sys M.extData.d prm a.proof.active a.proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P (firstMessage sys a.proof a.claims) l
        (M.ext.toModel (singleLookupZk M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (singleLookupZk M sys (spongeToFS s₀ f) a).2) := by
  obtain ⟨hshape, -, -, hcheck⟩ :=
    single_checks_of_acceptsZk M sys prm ι (f := spongeToFS s₀ f) hacc
  have hhdr : HeaderOk sys B (singleHeaderZk a) :=
    headerOk_of_shapeOkZk sys prm B hshape (hdr := singleHeaderZk a) rfl rfl hcov.claims
      hcov.claim_len
  have hpre : PreOk sys B a.preamble :=
    ⟨hcov.shards, fun h hh => by
        rw [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)]; exact hhdr,
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hcov.shards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensorMultiZk M sys prm a.proof
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMultiZk M sys prm a.proof
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensorMultiZk M sys prm a.proof
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMultiZk M sys prm a.proof
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hmid : ∀ o ∈ ([] : RawMsg F EF D), ∃ a : F, o = .base a :=
    fun o ho => absurd ho List.not_mem_nil
  have hup := hunp a.proof (firstMessage sys a.proof a.claims) [] _ _ _ _ hmid hshape hγ hs
    hcheck
  obtain ⟨hres, htwo, ht⟩ := shard_goodTensorMultiPrunedSpongeJZk s₀ M sys prm ι hcap
    (singleVariant sys B) B hgoodQ hFail hheightOk hP hnil hgood hf a.proof
    (firstMessage sys a.proof a.claims) [] hm0 hmid hout (List.prefix_refl l) hdec hpre
    (hdr := singleHeaderZk a) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ hβ hγ rfl hup
  exact ⟨⟨_, _, hres⟩, htwo, ht⟩

/-- **Ideal-model soundness of the hiding single-proof verifier, constraints**, for any number
of circuits and active circuits, beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`), under
any bound `εpcs` on the round errors of the joint opening protocol at the hiding shapes and given
the unpruning of accepted hiding checks (`UnpruneZk`): an adversary making `Q` oracle queries
produces, with probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`
(`N = Q + shardQueriesPrunedSponge sys B twoAdicity`), a covered hiding single proof that the
verifier accepts and whose active circuits have no member of their joint Johnson ball satisfying
their constraints (`CFailJMZk`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJMZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1) ∧
          SingleViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJMZkU_le s₀ M sys prm hcap θ B sw (singleVariant sys B)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots
      hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨⟨α, ζ, hno⟩, -, -⟩ := verifyTensorMultiArityPrunedSpongeJZk_good s₀ M sys prm ι
    hcap B hN hcast (goodOfDoomedZk_sdoomedTensorMultiJMZk hfixed hθρ)
    failCongrZk_cFailJMZk hheightOk (fun _ _ h => h)
    (sdoomedTensorMultiJMZkU_nil M sys prm hcap θ B sw _) hgood hf (hunp f) (attempt a) hcomp
    hacc hcov
  exact hno hfail

/-- **Ideal-model constraint soundness of the hiding single-proof verifier**, without the
unpruning hypothesis (`unpruneZk`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJZk_closed [Fintype K] [Fintype D]
    [Nonempty D] (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJMZk M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1) ∧
          SingleViolatesTensorPrunedSpongeJZk s₀ M sys prm θ sw l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_verifyTensorMultiArityPrunedSpongeJZk s₀ M sys prm ι hcap θ B hfixed hheightOk hN
    hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    (unpruneZk s₀ M sys prm ι hcap) hadv attempt

/-! ## 3. Constraints and lookup balance -/

/-- **The hiding single proof violates its constraints or its lookups are unbalanced**: its
header satisfies `G` and no tuple of its hiding ball, read through
`unsaltCom sw (spongeCommittedRow l)` at its lookup challenges, satisfies `Ok` with balanced lookup
messages (those of the proof and of the claims; there are no messages). -/
def SingleViolatesOrUnbalancedJ1Zk (sw : ℕ)
    (Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop)
    (G : ShardHeader F D → Prop) (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) :
    Prop :=
  G (singleHeaderZk a) ∧
    ¬ SingleShardSoundJZk M sys prm θ Ok (M.baseRows (unsaltCom sw (spongeCommittedRow l)))
        a.preamble (singleHeaderZk a) a.proof (singleLookupZk M sys (spongeToFS s₀ f) a).1
        (singleLookupZk M sys (spongeToFS s₀ f) a).2

/-- **Deterministic soundness of an accepted hiding single proof with lookup balance in a good
log.** For good shard events `E` with the residual property for `Ok` on the headers satisfying
`G`: an accepted covered hiding single proof, whose verification run ends in a good log of the
one-shard state function on unsalted readings at `singleVariant`, does not violate its
constraints or its lookup balance, given the unpruning of accepted hiding checks against the
oracle. -/
theorem verifyTensorMultiArityPrunedSpongeJ1Zk_good [Fintype K]
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    {E : JEventsZk F EF D K} {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop} {G : ShardHeader F D → Prop} (hR : E.ResidualOn M sys prm Ok G θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1LZkU M sys prm hcap sw (singleVariant sys B) θ B E)
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (hunp : UnpruneZk s₀ M sys prm ι hcap f)
    (a : SAttemptPrunedZk F EF D S) {l₀ : Log (STAnsSponge F EF D K fslots slots width)}
    {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a = true)
    (hcov : SingleCoveredZk B a) :
    ¬ SingleViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw Ok G l f a := by
  rintro ⟨hG, hviol⟩
  set β := (singleLookupZk M sys (spongeToFS s₀ f) a).1
  set γ := (singleLookupZk M sys (spongeToFS s₀ f) a).2
  set com := M.baseRows (unsaltCom sw (spongeCommittedRow l))
  obtain ⟨⟨α, ζ, hno⟩, -, hT⟩ := verifyTensorMultiArityPrunedSpongeJZk_good s₀ M sys prm ι
    hcap B hN hcast (goodOfDoomedZk_sdoomedTensorMultiJ1LZk hE) (failCongrZk_of_goodOn hE)
    hheightOk (P := sdoomedTensorMultiJ1LZkU M sys prm hcap sw (singleVariant sys B) θ B E)
    (fun _ _ h => h) (sdoomedTensorMultiJ1LZkU_nil M sys prm hcap sw _ θ B E) hgood hf hunp a hout
    hacc hcov
  obtain ⟨hshape, hzero, hclaims, -⟩ :=
    single_checks_of_acceptsZk M sys prm ι (f := spongeToFS s₀ f) hacc
  have hhdrOk : HeaderOk sys B (singleHeaderZk a) :=
    headerOk_of_shapeOkZk sys prm B hshape (hdr := singleHeaderZk a) rfl rfl hcov.claims
      hcov.claim_len
  have hpre : PreOk sys B a.preamble :=
    ⟨hcov.shards, fun h hh => by
        rw [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)]; exact hhdrOk,
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdrOk
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hhdr1 : a.preamble.headers = #[singleHeaderZk a] := rfl
  -- The lookup clauses of the logical transcript of the shard.
  obtain ⟨msgs, chals, hP, hlen2, hraw0, hcom0, hβc, hγc⟩ := hT
  have hdecU : (singleVariant (EF := EF) sys B).dec0 (rawAt (unsaltMsgs sw msgs) 0) =
      some a.preamble := by
    rw [rawAt_unsaltMsgs, hraw0]; exact hdec
  have hbal := ((hP a.preamble hdecU hpre).1 (singleHeaderZk a) hhdr1).2
    (by rw [length_unsaltMsgs]; exact hlen2)
  rw [hβc, hγc] at hbal
  have hc1 : com (singleHeaderZk a).stage1Commit =
      M.baseRows (comAt (unsaltMsgs sw msgs) 0) (singleHeaderZk a).stage1Commit := by
    refine baseRows_congrZk M ?_
    rw [comAt_unsaltMsgs, hcom0]
    refine unsaltCom_congr (ite_eq_left ?_).symm
    rw [hdigs]
    exact List.mem_append_right _ List.mem_cons_self
  have hc3 : ∀ root, sys.preprocessedCommit = some root →
      com root = M.baseRows (comAt (unsaltMsgs sw msgs) 0) root := by
    intro root hroot
    refine baseRows_congrZk M ?_
    rw [comAt_unsaltMsgs, hcom0]
    refine unsaltCom_congr (ite_eq_left ?_).symm
    rw [hdigs, hroot]
    exact List.mem_append_left _ List.mem_cons_self
  -- No constraint failure, hence a tuple of the ball satisfying `Ok`.
  have hCF : ¬ E.CF (viewOfProofZk M (singleHeaderZk a) a.proof β γ) com := fun h =>
    hno ((hE.congrC (viewOfProofZk M (singleHeaderZk a) a.proof β γ)
      ⟨singleHeaderZk a, a.proof.stage2Commit, a.proof.quotientCommit, _, _, _, _, α, ζ⟩
      com com trivial rfl rfl rfl rfl rfl rfl rfl
      rfl fun _ _ => rfl).mp h)
  obtain ⟨V, hV, hok, hres⟩ := hR (singleHeaderZk a) a.proof β γ com hG hshape rfl rfl rfl
    hclaims hCF
  refine hviol ⟨V, hV, hok, ?_⟩
  by_contra hnb
  have hU : InShardBallZk M sys prm (M.baseRows (comAt (unsaltMsgs sw msgs) 0))
      (singleHeaderZk a).active (singleHeaderZk a).logDegrees (singleHeaderZk a).stage1Commit
      default default θ w01 (projShard01 sys V) :=
    (inShardBallZk01_congr hc1 hc3).mp
      (inShardBallZk_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hV)
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal (projShard01 sys V) hU hnb)
  have hres' := hres fun it hit => hne it (by
    rw [allTupleItems]
    exact List.mem_append_left _ hit)
  -- The single proof has no messages: their accumulator is `0`.
  have hmsgs : (messagesAccumulator β γ
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true := rfl
  have hm : M.ext.toModel (messagesAccumulator β γ
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (a.preamble.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hsumZero : M.ext.toModel (messagesAccumulator β γ
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual a.proof) = 0 := by
    have hmsg0 : (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
    rw [hmsg0, M.ext.map_zero, zero_add]
    exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres', ← hm, add_comm]
  exact hsumZero

/-- **Ideal-model soundness of the hiding single-proof verifier with lookup balance, for any
good events**: for shard events good on every header, with the residual property for `Ok` on the
headers satisfying `G`, an adversary making `Q` oracle queries produces, with probability at
most `N * εmax + 3 N ^ 2 / (2 |D|)` (`N = Q + shardQueriesPrunedSponge sys B twoAdicity`), a
covered hiding single proof that the verifier accepts, whose header satisfies `G` and which has
no tuple of its hiding ball satisfying `Ok` with balanced lookup messages. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_of_events [Fintype K] [Fintype D]
    [Nonempty D] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    {E : JEventsZk F EF D K} {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop} {G : ShardHeader F D → Prop} (hR : E.ResidualOn M sys prm Ok G θ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L zb εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1) ∧
          SingleViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw Ok G l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ1ZkU_le M sys prm hcap sw s₀ (singleVariant sys B) θ B E
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hE hεpcs hθ0 hθ1
      hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys prm ι hcap θ B hheightOk hN hcast
    hE hR hgood hf (hunp f) (attempt a) hcomp hacc hcov hviol

/-- **The hiding single proof violates its constraints or its lookups are unbalanced**: no tuple
of its hiding ball satisfies the constraints of the hiding check (`tupleOkZk`: the masked check
with more than one active circuit) with balanced lookup messages. -/
def SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk (sw : ℕ)
    (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPrunedZk F EF D S) :
    Prop :=
  SingleViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw (tupleOkZk M sys prm θ) (fun _ => True) l f a

/-- **Ideal-model soundness of the hiding single-proof verifier with lookup balance**, any number
of circuits and of active circuits, beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`),
under any bound `εpcs` on the round errors of the joint opening protocol at the hiding shapes:
an adversary making `Q` oracle queries produces, with probability at most
`N * εmax + 3 N ^ 2 / (2 |D|)` (`N = Q + shardQueriesPrunedSponge sys B twoAdicity`), a covered
hiding single proof that the verifier accepts and which has no tuple of its hiding ball
satisfying the constraints of the hiding check with balanced lookup messages. The round errors
are `roundErrJ1Zk` with the `ζ` bound `zetaBoundZkMasked`; the unpruning is discharged
(`unpruneZk`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed [Fintype K] [Fintype D]
    [Nonempty D] (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1) ∧
          SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_of_events s₀ M sys prm ι hcap θ B
    hheightOk htwo hN hcast (JEventsZk.goodOn_hidingZk hfixed hθ0 hθ1 hgap hL hθρ)
    (residualOn_hidingZk hplain h2 (by omega) θ) hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit
    hquery hwidth hpcs hε h0 (unpruneZk s₀ M sys prm ι hcap) hadv attempt

end SingleZk

end Cryptix.CertiFRI.Exec.Stark
