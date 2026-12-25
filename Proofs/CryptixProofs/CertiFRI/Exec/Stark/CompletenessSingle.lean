import CryptixProofs.CertiFRI.Exec.Stark.CompletenessUnpinned

/-!
# Completeness of the single-proof verifier without pinning

The single-proof verifiers `verifyTensor` (binary folding) and `verifyTensorMultiArity`
(variable-arity folding), `Cryptix/CertiFRI/Stark/Verifier.lean`, absorb the first message of one proof
(`firstMessage`: the sizes of the system, the activation bitmap, the commitment to the fixed
traces, the commitment to the main traces, the log trace heights and the claims), squeeze `β`,
`γ`, and run the checks that follow the lookup challenges from the state after them. The sum
leaving the last circuit must be zero.

## The honest single proof

The first message reads only the bitmap, the stage-1 commitment and the log trace heights of the
proof, which the honest prover fixes before any challenge: they are the fields of the shard's
header (`honestHeader`). So the first message of the honest proof is that of its header
(`headerFirstMessage`, `firstMessage_honestShardProofUnpinned`), the lookup challenges come from
the header alone (`honestSingleLookup`), and the honest single proof is the honest shard proof
without pinning (`honestShardProofUnpinned`) made from the state after them
(`honestSingleProof`).

## Main results

* `checkAfterChallengesTensorOf_honest`: from any state `s`, the checks that follow the lookup
  challenges accept the honest shard proof made from `s`, under the hypotheses of
  `shardOkTensorOf_honest` (`Exec/Stark/CompletenessUnpinnedShard.lean`) at `s`.
* `verifyTensorOf_honest`: the single-proof verifier accepts the honest single proof with the
  witness's claims when those hypotheses hold at the challenges of the run and the lookup sum
  leaving the last circuit is zero.
* `verifyTensorOf_complete`: for a witness whose zeros hold on its rows and whose messages are
  balanced (as a batch of one shard without messages, `Balanced (honestBatchItems … ⟨#[w], #[]⟩)`),
  the single-proof verifier accepts the honest single proof with the honest polynomials unless a
  failure event happens at the challenges of the run: a vanishing lookup denominator at `β`, `γ`
  (`BatchDenominatorsOk` of the batch of one shard), or a bad out-of-domain point
  (`ShardPointsGoodU`). These are the events of `ChallengesGoodU` for that batch, whose density
  `fractionLE_not_challengesGoodU` bounds.

The prover is a mathematical function: no prover program is certified.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

/-! ## The verifiers by folding arity -/

/-- The checks that follow the lookup challenges, with the tensor-batched opening check:
`checkAfterChallengesTensorMultiArity` if `multiArity`, `checkAfterChallengesTensor` otherwise. -/
def checkAfterChallengesTensorOf [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : System F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) (s : σ) (β γ acc : EF) :
    Bool :=
  if multiArity then
    checkAfterChallengesTensorMultiArity inputMmcs friMmcs chal sys proof s β γ acc
  else checkAfterChallengesTensor inputMmcs friMmcs chal sys proof s β γ acc

/-- The single-proof verifier without pinning: `verifyTensorMultiArity` if `multiArity`,
`verifyTensor` otherwise. -/
def verifyTensorOf [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (claims : Array (Array F)) (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    Bool :=
  if multiArity then verifyTensorMultiArity inputMmcs friMmcs chal init sys claims proof
  else verifyTensor inputMmcs friMmcs chal init sys claims proof

/-- `verifyTensorOf` is the single-proof check with `checkAfterChallengesTensorOf` after the
lookup challenges. -/
theorem verifyTensorOf_eq [Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : System F D)
    (claims : Array (Array F)) (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    verifyTensorOf multiArity inputMmcs friMmcs chal init sys claims proof =
      (shapeOk sys proof && residual proof == 0 &&
        ((claimsAccumulator
            (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).1
            (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).2.1
            claims).1 &&
          checkAfterChallengesTensorOf multiArity inputMmcs friMmcs chal sys proof
            (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).2.2
            (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).1
            (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).2.1
            (claimsAccumulator
              (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).1
              (lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))).2.1
              claims).2)) := by
  cases multiArity <;> rfl

/-! ## The checks after the lookup challenges, from any state -/

section After

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The condition of the opening prover at the call the honest proof without pinning makes when
it is made from the state `s`: at the state after `ζ`, on the committed data of the shard and its
opening claims. At `s = chal.observe s₀ (observeNat h)` it is `ShardPreU … s₀ β γ h`. -/
def ShardPreAt {IP CP : Type}
    {check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool}
    (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)
    (prover : PcsProver M commitIn check) (w : ShardWitness F) (P : ShardPolys K) (s : σ)
    (β γ : EF) : Prop :=
  prover.pre
    (mainChallenges chal s
      (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).state
    sys.fri
    (shardCommitted M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ w.claims).2)
      (M.ext.toModel (mainChallenges chal s
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).alpha))
    (openingClaims sys (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)
      (mainChallenges chal s
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).zeta)

/-- **The checks after the lookup challenges accept the honest shard proof made from any
state.** For the lookup challenges `β`, `γ` and the state `s`, the honest shard proof without
pinning made from `s` has the shape the system fixes, and the checks that follow the lookup
challenges (binary or variable-arity folding) accept it from `s` with the lookup sum of the
witness's claims entering its first circuit, under the hypotheses of `shardOkTensorOf_honest`
at `s`. -/
theorem checkAfterChallengesTensorOf_honest [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (s : σ) (β γ : EF)
    (hP : P.Honest M sys T w (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ w.claims).2))
    (hgood : ShardPointsGoodU M sys w
      (M.ext.toModel (mainChallenges chal s
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).zeta))
    (hpre : ShardPreAt M sys T commitIn chal prover w P s β γ := by trivial) :
    shapeOk sys (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ) = true ∧
      checkAfterChallengesTensorOf multiArity inputMmcs friMmcs chal sys
        (honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ) s β γ
        (claimsAccumulator β γ w.claims).2 = true := by
  have hiff := isNone_iff_of_commit M sys T commitIn hcommit
  have hpcs0 := hpcs
  set d := ExtensionOps.degree (F := F) (EF := EF)
  set βK := M.ext.toModel β
  set γK := M.ext.toModel γ
  set accK := M.ext.toModel (claimsAccumulator β γ w.claims).2
  set stage2 := commitIn (stage2Mats M sys w P βK γK accK)
  set accs : Array EF :=
    ((activeIndices w.active).zipIdx.map fun p => rep M (P.accOut βK γK accK p.2)).toArray
  set a := chal.sampleExt (chal.observeAll s (.digest stage2 :: accs.toList.map .ext))
  set αK := M.ext.toModel a.1
  set quot := commitIn (quotientMats M sys w P βK γK accK αK)
  set z := chal.sampleExt (chal.observe a.2 (.digest quot))
  set op := prover.prove z.2 sys.fri (shardCommitted M sys T w P βK γK accK αK)
    (openingClaims sys
      (shardSkeleton M sys T commitIn w P βK γK accK αK (M.ext.toModel z.1) stage2 quot
        (emptyFriProof (F := F) (EF := EF) (D := D))) z.1)
  set prf := shardSkeleton M sys T commitIn w P βK γK accK αK (M.ext.toModel z.1) stage2 quot op
  have hproof : honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ = prf :=
    rfl
  have hch : mainChallenges chal s prf = ⟨a.1, z.1, z.2⟩ := rfl
  rw [hproof, hch] at hgood
  rw [hproof]
  simp only [pcsShapeOkU, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hpcs
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hle⟩, hcap⟩ := hpcs
  have hmemS : ∀ pos < (activeIndices w.active).length,
      ∃ m ∈ (starkShape sys d w.active w.logDegrees).flatten,
        m.logDegree = w.logDegrees.getD pos 0 := by
    intro pos hpos
    obtain ⟨ci, hci⟩ := exists_mem_zipIdx hpos
    exact ⟨⟨w.logDegrees.getD pos 0, (sys.circuits.getD ci default).mainWidth, 2⟩,
      List.mem_flatten.mpr ⟨traceShapes (activeIndices w.active) w.logDegrees
        (fun ci => (sys.circuits.getD ci default).mainWidth) 2, by simp [starkShape],
        List.mem_map.mpr ⟨(ci, pos), hci, rfl⟩⟩, rfl⟩
  have htwo : ∀ pos < (activeIndices w.active).length,
      w.logDegrees.getD pos 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro pos hpos
    obtain ⟨m, hm, hk⟩ := hmemS pos hpos
    rw [← hk]
    exact (le_logMaxHeight hm).trans hle
  have hshape : Stark.shapeOk sys prf = true :=
    shapeOk_skeleton M sys T commitIn hrank hT hiff w P hw _ _ _ _ _ _ _ _
  have hzeta : zetaOk prf z.1 = true :=
    zetaOk_of_good M prf z.1 hgood.1 fun pos hpos => hgood.2.1 pos hpos
  have hcl : claimShape (openingClaims sys prf z.1) = starkShape sys d w.active w.logDegrees :=
    claimShape_skeletonU M sys T commitIn hrank hT hiff w P hw βK γK accK αK z.1 stage2 quot op
  have hcapOk : tensorCapOk sys.fri (claimShape (openingClaims sys prf z.1)) = true := by
    rw [hcl]; exact hcap
  have hpcsOk := pcsCheck_honestU M sys T commitIn _ prover hrank hT hcommit w P hw
    hpcs0 βK γK accK αK z.1 z.2 hP hgood hpre
  have hcons : constraintsOk sys prf β γ (claimsAccumulator β γ w.claims).2 a.1 z.1 = true :=
    constraintsOk_skeleton M sys T commitIn hfixed hrank w P hw β γ _ a.1 z.1 stage2 quot op hP
      (fun pos hpos => by have := htwo pos hpos; omega) fun pos hpos => hgood.2.1 pos hpos
  refine ⟨hshape, ?_⟩
  unfold checkAfterChallengesTensorOf
  cases multiArity
  · simp only [pinnedPcsCheck, Bool.false_eq_true, ↓reduceIte] at hpcsOk
    simp only [Bool.false_eq_true, ↓reduceIte, checkAfterChallengesTensor, Bool.and_eq_true]
    exact ⟨⟨⟨hzeta, hcapOk⟩, hpcsOk⟩, hcons⟩
  · simp only [pinnedPcsCheck, ↓reduceIte] at hpcsOk
    simp only [↓reduceIte, checkAfterChallengesTensorMultiArity, Bool.and_eq_true]
    exact ⟨⟨⟨hzeta, hcapOk⟩, hpcsOk⟩, hcons⟩

end After

/-! ## The honest single proof -/

section Single

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)

/-- What the single-proof verifier absorbs before the lookup challenges, from a shard header: the
sizes of the system, the header's activation bitmap, the commitment to the fixed traces, the
header's commitment to the main traces, its log trace heights and its claims. -/
def headerFirstMessage (h : ShardHeader F D) : List (Observation F EF D) :=
  shapeMessage sys ++ activeMessage h.active ++ fixedMessage sys
    ++ [.digest h.stage1Commit] ++ h.logDegrees.toList.map observeNat
    ++ claimsMessage h.claims

/-- **The first message of the honest proof is that of its header**, whatever the state it is
made from and the lookup challenges it uses. -/
theorem firstMessage_honestShardProofUnpinned {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (s : σ) (β γ : EF) :
    firstMessage sys (honestShardProofUnpinned M sys T commitIn chal prove w P s β γ) w.claims =
      headerFirstMessage (EF := EF) sys (honestHeader M sys commitIn w P) := rfl

/-- The lookup challenges `β`, `γ` of the honest single-proof run from the state `init`, with the
state after them: squeezed after the first message of the header. -/
noncomputable def honestSingleLookup (w : ShardWitness F) (P : ShardPolys K) (init : σ) :
    EF × EF × σ :=
  lookupChallenges chal
    (chal.observeAll init (headerFirstMessage sys (honestHeader M sys commitIn w P)))

/-- **The honest single proof** without pinning, from the challenger state `init`: the honest
shard proof made from the state after the lookup challenges of the header. -/
noncomputable def honestSingleProof {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (init : σ) : Proof F EF D IP CP :=
  honestShardProofUnpinned M sys T commitIn chal prove w P
    (honestSingleLookup M sys commitIn chal w P init).2.2
    (honestSingleLookup M sys commitIn chal w P init).1
    (honestSingleLookup M sys commitIn chal w P init).2.1

/-- The out-of-domain point of the honest single-proof run, as the verifier derives it. -/
noncomputable def honestSingleZeta {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (init : σ) : EF :=
  (mainChallenges chal (honestSingleLookup M sys commitIn chal w P init).2.2
    (honestSingleProof M sys T commitIn chal prove w P init)).zeta

/-- The lookup challenges the verifier derives from the honest single proof are those of its
header. -/
theorem lookupChallenges_honestSingleProof {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (init : σ) :
    lookupChallenges chal (chal.observeAll init
        (firstMessage sys (honestSingleProof M sys T commitIn chal prove w P init) w.claims)) =
      honestSingleLookup M sys commitIn chal w P init := rfl

/-- The value in the model of the sum leaving the last circuit of the honest shard proof. -/
theorem toModel_residual_honestShardProofUnpinned {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (s : σ) (β γ : EF)
    (hne : activeIndices w.active ≠ []) :
    M.ext.toModel (residual (honestShardProofUnpinned M sys T commitIn chal prove w P s β γ)) =
      P.accOut (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (claimsAccumulator β γ w.claims).2)
        ((activeIndices w.active).length - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, (activeIndices w.active).length = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hne)).symm⟩
  simp only [Stark.residual, honestShardProofUnpinned, shardSkeleton,
    Array.back?_eq_getElem?, List.size_toArray, List.length_map, List.length_zipIdx, hn,
    Nat.add_sub_cancel, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem (show n < (activeIndices w.active).length by omega),
    Option.map_some, Option.getD_some, Nat.zero_add]
  exact Function.surjInv_eq M.surj _

end Single

/-! ## Completeness -/

section Main

variable [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **Completeness of the single-proof verifier without pinning.** The single-proof verifier
(binary or variable-arity folding) accepts the honest single proof with the witness's claims when
the hypotheses of `checkAfterChallengesTensorOf_honest` hold at the challenges of the run, the
claims have no vanishing lookup denominator, and the lookup sum leaving the last circuit is
zero. -/
theorem verifyTensorOf_honest [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (w : ShardWitness F) (P : ShardPolys K) (init : σ) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (hclaims : (claimsAccumulator (honestSingleLookup M sys commitIn chal w P init).1
      (honestSingleLookup M sys commitIn chal w P init).2.1 w.claims).1 = true)
    (hP : P.Honest M sys T w (M.ext.toModel (honestSingleLookup M sys commitIn chal w P init).1)
      (M.ext.toModel (honestSingleLookup M sys commitIn chal w P init).2.1)
      (M.ext.toModel (claimsAccumulator (honestSingleLookup M sys commitIn chal w P init).1
        (honestSingleLookup M sys commitIn chal w P init).2.1 w.claims).2))
    (hgood : ShardPointsGoodU M sys w
      (M.ext.toModel (honestSingleZeta M sys T commitIn chal prover.prove w P init)))
    (hres : P.accOut (M.ext.toModel (honestSingleLookup M sys commitIn chal w P init).1)
      (M.ext.toModel (honestSingleLookup M sys commitIn chal w P init).2.1)
      (M.ext.toModel (claimsAccumulator (honestSingleLookup M sys commitIn chal w P init).1
        (honestSingleLookup M sys commitIn chal w P init).2.1 w.claims).2)
      ((activeIndices w.active).length - 1) = 0)
    (hpre : ShardPreAt M sys T commitIn chal prover w P
      (honestSingleLookup M sys commitIn chal w P init).2.2
      (honestSingleLookup M sys commitIn chal w P init).1
      (honestSingleLookup M sys commitIn chal w P init).2.1 := by trivial) :
    verifyTensorOf multiArity inputMmcs friMmcs chal init sys w.claims
      (honestSingleProof M sys T commitIn chal prover.prove w P init) = true := by
  set lk := honestSingleLookup M sys commitIn chal w P init with hlk
  obtain ⟨hshape, hcheck⟩ := checkAfterChallengesTensorOf_honest M sys T multiArity inputMmcs
    friMmcs chal commitIn prover hfixed hrank hT hcommit w P hw hpcs lk.2.2 lk.1 lk.2.1 hP hgood
    hpre
  have hne : activeIndices w.active ≠ [] := by
    have := hw
    simp only [shardWitnessOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      at this
    exact this.1.1.2
  have hresB : (residual (honestSingleProof M sys T commitIn chal prover.prove w P init) == 0)
      = true := by
    refine (M.ext.beq_iff _ _).mpr ?_
    rw [M.ext.map_zero]
    exact (toModel_residual_honestShardProofUnpinned M sys T commitIn chal prover.prove w P
      lk.2.2 lk.1 lk.2.1 hne).trans hres
  rw [verifyTensorOf_eq, lookupChallenges_honestSingleProof]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hshape, hresB⟩, hclaims, hcheck⟩

omit [DecidableEq K] in
/-- The messages of the batch of one shard without messages are those of the shard. -/
theorem honestBatchItems_single (w : ShardWitness F) :
    honestBatchItems M sys T (⟨#[w], #[]⟩ : BatchWitness F) = honestShardItems M sys T w := by
  simp [honestBatchItems, honestMsgItems, BatchWitness.shardAt]

/-- **Completeness of the single-proof verifier without pinning for a satisfying witness.**

Under the hypotheses of `verifyBatchTensorOf_complete` (`Exec/Stark/CompletenessUnpinned.lean`)
for the batch of one shard `w` without messages, the single-proof verifier (binary folding, or
variable-arity folding if `multiArity`) accepts the honest single proof with the honest
polynomials and the witness's claims, unless a failure event happens at the challenges of the
run: a vanishing lookup denominator at `β`, `γ` (`BatchDenominatorsOk`), or a bad out-of-domain
point (`ShardPointsGoodU`). -/
theorem verifyTensorOf_complete [Inhabited D]
    (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
    (prover : PcsProver M commitIn (pinnedPcsCheck multiArity inputMmcs friMmcs chal))
    (hindep : M.extData.IndepOver (baseField M))
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit =
      if fixedCircuits sys = [] then none else some (commitIn (fixedMatsF M sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
    (w : ShardWitness F) (init : σ) (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys (ExtensionOps.degree (F := F) (EF := EF)) w = true)
    (hfit : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true)
    (hzeros : ZerosHold M sys T w)
    (hbal : Balanced (honestBatchItems M sys T (⟨#[w], #[]⟩ : BatchWitness F)))
    (hden : BatchDenominatorsOk M sys T (⟨#[w], #[]⟩ : BatchWitness F)
      (M.ext.toModel (honestSingleLookup M sys commitIn chal w
        (honestShardPolys M sys T w) init).1)
      (M.ext.toModel (honestSingleLookup M sys commitIn chal w
        (honestShardPolys M sys T w) init).2.1))
    (hgood : ShardPointsGoodU M sys w
      (M.ext.toModel (honestSingleZeta M sys T commitIn chal prover.prove w
        (honestShardPolys M sys T w) init)))
    (hopen : ShardPreAt M sys T commitIn chal prover w (honestShardPolys M sys T w)
      (honestSingleLookup M sys commitIn chal w (honestShardPolys M sys T w) init).2.2
      (honestSingleLookup M sys commitIn chal w (honestShardPolys M sys T w) init).1
      (honestSingleLookup M sys commitIn chal w (honestShardPolys M sys T w) init).2.1 :=
      by trivial) :
    verifyTensorOf multiArity inputMmcs friMmcs chal init sys w.claims
      (honestSingleProof M sys T commitIn chal prover.prove w (honestShardPolys M sys T w) init)
      = true := by
  set P : ShardPolys K := honestShardPolys M sys T w with hP
  set lk := honestSingleLookup M sys commitIn chal w P init with hlk
  rw [honestBatchItems_single] at hbal
  have hden' : ∀ it ∈ honestShardItems M sys T w,
      M.ext.toModel lk.1 + (fpPoly it.2).eval (M.ext.toModel lk.2.1) ≠ 0 := fun it hit =>
    hden it (by rw [honestBatchItems_single]; exact hit)
  have hci : ∀ ci ∈ activeIndices w.active, ci < sys.circuits.size := by
    intro ci hmem
    have := lt_of_mem_activeIndices hmem
    have hsz := hw
    simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq] at hsz
    rw [← hsz.1.1.1]
    exact this
  have hcircAt : ∀ p < (activeIndices w.active).length,
      circAt sys w p ∈ sys.circuits.toList := by
    intro p hp
    refine getD_mem_circuits sys (hci _ ?_)
    rw [circuitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  have hmemClaim : ∀ it ∈ honestClaimItems M w.claims, it ∈ honestShardItems M sys T w :=
    fun it hit => List.mem_append_left _ hit
  have hmemRow : ∀ p < (activeIndices w.active).length,
      ∀ it ∈ honestRowItems M sys T w p, it ∈ honestShardItems M sys T w :=
    fun p hp it hit =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, hit⟩)
  have hclAcc := messagesAccumulator_of_ne M lk.1 lk.2.1
    (w.claims.toList.map fun claim => (claim, (1 : F))) (fun msg hmsg => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmsg
      exact hden' _ (hmemClaim _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  refine verifyTensorOf_honest M sys T multiArity inputMmcs friMmcs chal commitIn prover
    hfixed hrank hT hcommit w P init hw hpcs hclAcc.1
    (honestShardPolys_honest M sys T w hindep hT hw htwo
      (fun p hp => hplain _ (getD_mem_circuits sys
        (hci _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))))
      (fun p hp => hwidth _ (getD_mem_circuits sys
        (hci _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))))
      hfit hzeros _ _ _ ?_) hgood ?_ hopen
  · intro p hp r hr l hl
    obtain ⟨ci, pos⟩ := p
    dsimp only at hp hr hl ⊢
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    have hpos : pos < (activeIndices w.active).length :=
      (List.getElem?_eq_some_iff.mp hget).1
    have hcircAt' : circAt sys w pos = sys.circuits.getD ci default := by
      rw [circAt, circuitAt_of_mem hp]
    have hitem : ((rowBuf M.base.toModel (sys.circuits.getD ci default)
          (2 ^ w.logDegrees.getD pos 0)
          (M.gen (w.logDegrees.getD pos 0))
          (baseCols M sys T w pos) r).getD l.multiplicity 0,
        l.args.toList.map fun a => (rowBuf M.base.toModel (sys.circuits.getD ci default)
          (2 ^ w.logDegrees.getD pos 0)
          (M.gen (w.logDegrees.getD pos 0))
          (baseCols M sys T w pos) r).getD a 0) ∈
        honestRowItems M sys T w pos := by
      rw [honestRowItems, circuitItems, hcircAt']
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩
    rw [messageVal_eq_eval]
    exact hden' _ (hmemRow pos hpos _ hitem)
  · have hpos : 0 < (activeIndices w.active).length := by
      have hsz := hw
      simp only [shardWitnessOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
        at hsz
      exact List.length_pos_of_ne_nil hsz.1.1.2
    show accChain M sys T w _ _ _ ((activeIndices w.active).length - 1 + 1) = _
    rw [Nat.sub_add_cancel hpos, accChain_eq M sys T _ _ _ _ _
      (fun p hp => (hplain _ (hcircAt p hp)).1),
      show claimsAccumulator lk.1 lk.2.1 w.claims = messagesAccumulator lk.1 lk.2.1
        (w.claims.toList.map fun claim => (claim, (1 : F))) from rfl,
      hclAcc.2]
    have hcl : ((w.claims.toList.map fun claim => (claim, (1 : F))).map fun msg =>
        (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) = honestClaimItems M w.claims := by
      rw [List.map_map]; rfl
    rw [hcl, ← lookupSum_append]
    exact lookupSum_eq_zero_of_balanced hbal _ _

end Main

end Cryptix.CertiFRI.Exec.Stark
