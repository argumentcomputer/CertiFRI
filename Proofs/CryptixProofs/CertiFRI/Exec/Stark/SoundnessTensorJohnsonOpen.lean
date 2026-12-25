import CryptixProofs.CertiFRI.Exec.Stark.JohnsonOpenLink
import CryptixProofs.CertiFRI.Exec.Stark.StateTensorJohnsonOpen
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonLogup

/-!
# The one-shard tensor verifier in a good log of the refined state function (binary folding)

The deterministic half of soundness for the binary single-shard tensor verifier, for the state
function `sdoomedTensorJ1O` (`Exec/Stark/OneShardOpenDefs.lean`), which charges the constraint
rounds member by member and keeps the opening protocol doomed whatever those rounds did. An
accepted one-shard batch, whose verification ran in a log that is good for that state function,
has the selection facts `SingleShardOpenJ` under the committed rows of the log: a member of the
shard ball that opens to the proof's values at the out-of-domain point exists, every such member
satisfies the constraints and has balanced lookups, and distinct members of the stage-1 ball
differ at that point.

## Main results

* `ShardOpenFacts`, `shard_openTensorJ1_of_doomedL`: the facts of one shard from the final state.
* `shard_openTensorSpongeJ1_of_derive_verify`, `shard_openTensorPrunedSpongeJ1`: the same from a
  good log, for the sponge transcript and pruned Merkle paths.
* `zetaOfBatchTensor`: the out-of-domain point the verifier samples for shard `0` of a batch.
* `verifyBatchTensorPrunedSpongeJ1O_good`: the facts `SingleShardOpenJ` of an accepted one-shard
  batch.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  projHashLog_append projHashLog_dlookup queryBound_mapHashToSponge run_mapHashToSponge
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The ball under two committed-row maps -/

section Congr

variable {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The shard ball reads the committed rows only under the four commitments of the shard. -/
theorem inShardBall_congr {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {W : Circuit F → ℕ}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2) (h3 : com quot = com' quot)
    (h4 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {U : ShardTuple sys active W K} :
    InShardBall M sys com active logDegrees stage1 stage2 quot θ W U ↔
      InShardBall M sys com' active logDegrees stage1 stage2 quot θ W U := by
  have hw : ∀ p i, circWord M sys com active logDegrees stage1 stage2 quot p i =
      circWord M sys com' active logDegrees stage1 stage2 quot p i := by
    intro p i
    unfold circWord
    split_ifs
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root => simp only; unfold StarkModel.colWord; rw [h4 root hpc]
    · unfold StarkModel.colWord; rw [h1]
    · unfold StarkModel.colWord; rw [h2]
    · unfold StarkModel.colWord; rw [h3]
  unfold InShardBall
  simp only [hw]

end Congr

/-! ## The facts of one shard -/

section Facts

variable (M : StarkModel F EF K) (sys : System F D)

/-- **The facts of one shard** for the committed rows `com`, the header `hdr` and the proof
`proof` of the shard, the out-of-domain point `ζ`, the challenges `β`, `γ` and the lookup sums:
a member of the ball with quotients opens to the values of the proof; every member that does
satisfies every constraint; distinct members of the stage-1 ball differ at `ζ`; and, when the
shard is the only one of `pre`, every unbalanced member of the stage-1 ball has a non-zero
balance polynomial at `β`, `γ`. -/
def ShardOpenFacts {InputProof CommitProof : Type} (θ : ℝ) (com : Compiled.Committed K D)
    (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) (β γ acc0 : K) (accs : Array K) :
    Prop :=
  (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W ∧
      OpensTo M sys hdr.active hdr.logDegrees proof ζ W) ∧
  (∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W →
      OpensTo M sys hdr.active hdr.logDegrees proof ζ W →
      ∀ i : Fin (activeIndices hdr.active).length,
        ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs ((activeIndices hdr.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices hdr.active)[i] default))
            (projShard12 M sys W i))) ∧
  ZetaSeparates01 M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit (M.ext.toModel ζ) ∧
  (pre.headers = #[hdr] →
    ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (C β)).eval γ ≠ 0)

end Facts

/-! ## One shard from the final state -/

section Shard

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
private theorem pcsDoomedTensorJointJ_iffO {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} {n : ℕ}
    (hn : min (msgs.length - 4) (hs.sup.params.rounds + 2) = n) :
    PcsDoomedTensorJointJ θ msgs chals hs ↔
      grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) n
        (pcsTTensor msgs chals hs.sup n) := by
  subst hn; rfl

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem commitments_openingClaimsO {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) :
    (openingClaims sys proof ζ).map (·.commitment) =
      #[proof.stage1Commit, proof.stage2Commit, proof.quotientCommit] ++
        match sys.preprocessedCommit with
        | some c => #[c]
        | none => #[] := by
  unfold openingClaims
  cases sys.preprocessedCommit <;> simp

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem baseRows_congrO {com com' : Compiled.Committed K D} {root : D}
    (h : com root = com' root) : M.baseRows com root = M.baseRows com' root := by
  funext dims i r
  unfold StarkModel.baseRows
  rw [h]

omit [DecidableEq F] [DecidableEq EF] in
/-- **The facts of one shard from the final state of `sdoomedTensorJ1O`.** The hypotheses are
those of `shard_goodTensorJ1_of_doomedL`, with the final state of the refined state function. -/
theorem shard_openTensorJ1_of_doomedL (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    (hhdr : pre.headers[V.shard (ms 2)]? =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    {shape : ClaimShape} (hsh : shape = starkShape sys M.extData.d proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = numRounds sys.fri shape)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw : ∀ j < msgs.length, rawAt msgs j = ms j)
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms j)
    (hdl : sdoomedTensorJ1O M sys V θ B msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D) {ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 0).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 1).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 3).field) (h0 : ms 0 = m0)
    (h2 : ms 2 = .ext γ :: (mid ++ secondMessage proof))
    (h3 : ms 3 = [.digest proof.quotientCommit])
    (h4 : ms 4 = (claimValues (openingClaims sys proof ζ)).toList.map .ext)
    (h5 : ∀ j, ms (5 + j) = messages sys.fri shape #[] #[] #[] proof.openingProof (j + 1))
    (hs : UAtTensor ms s 2 (.ext γ :: mid) false 0 0) (hacc : acc = (claimsAccumulator β γ claims).2)
    (hcheck : checkAfterChallengesTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) (uChallengerTensor fFS M.toFieldModel)
      sys proof s β γ acc = true)
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 4))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (5 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (5 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hrun : Outcome ((modelParams M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo)).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape) (tensorCoord sys.fri shape)
      (modelProof M.toFieldModel sys.fri shape proof.openingProof)
      (fun j => view M.toFieldModel sys.fri shape (messages sys.fri shape
        ((openingClaims sys proof ζ).map (·.commitment)) (claimPoints (openingClaims sys proof ζ))
        (claimValues (openingClaims sys proof ζ)) proof.openingProof j)) rT bF idx) l_h' b l_h₁) :
    ShardOpenFacts M sys θ (M.baseRows (committedRow l_h)) pre
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ proof ζ
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨hsj, hv2, hv3, hva, hcomOf, -, hpow, haccP⟩ :=
    shard_pcsTTensor_of_check M sys hheightOk hlb hl₁ hcol hf_h hhash_eq proof mid hmid hsh htwo hR
      hlen hraw hans hc0 hc2 hc3 hcK hshape β γ acc s hβ hγ hζ h2 h3 h4 h5 hs hacc hcheck hrT hbF
      hidx hrun
  -- The executable checks on the opened values of the proof.
  have hsh' : ∀ z, claimShape (openingClaims sys proof z) = shape := fun z => by
    rw [claimShape_openingClaims sys proof hshape z, ← M.degree_eq, ← hsh]
  have hshM : claimShape (openingClaims
      (InputProof := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      (CommitProof := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      sys proof ζ) = shape := hsh' ζ
  obtain ⟨hz, hc, -⟩ := checkAfterChallengesTensor_ufreeTensor M fFS
    (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
    (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) sys proof hshape β γ acc hs h2 h3
    (by rw [← hζ]; exact h4)
    (fun i hi => by
      rw [← hζ, hshM] at hi
      rw [h5 i, messages_succ_of_ltT _ _ _ _ _ _ hi])
    (by
      rw [← hζ, hshM, h5,
        messages_of_gtT _ _ _ _ _ _ (Nat.lt_succ_self _)]) hcheck
  rw [← hζ] at hz hc
  have hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup := by
    exact fun m hm => hsj.sup.final m hm
  -- The challenges of the view.
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have eβ : M.ext.toModel β = tFieldAt chals 0 := by
    rw [hβ, hfield 0 (by omega)]; exact hrep _
  have eγ : M.ext.toModel γ = tFieldAt chals 1 := by
    rw [hγ, hfield 1 (by omega)]; exact hrep _
  have eζ : M.ext.toModel ζ = tFieldAt chals 3 := by
    rw [hζ, hfield 3 (by omega)]; exact hrep _
  have eα : M.ext.toModel (Function.surjInv M.surj (answer fFS ms 2).field) = tFieldAt chals 2 := by
    rw [hfield 2 (by omega)]; exact hrep _
  have hβr : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγr : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  set hdr0 : ShardHeader F D := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
  set v := tViewOf M msgs chals hdr0 with hv
  have hvacc : M.ext.toModel v.acc0 = M.ext.toModel acc := by
    show M.ext.toModel (claimsAccumulator (rep M (tFieldAt chals 0))
      (rep M (tFieldAt chals 1)) claims).2 = _
    rw [hacc, hβr, hγr]
  have hvaccs : v.accs.map M.ext.toModel = proof.intermediateAccumulators.map M.ext.toModel := by
    show (((extsOf (rawAt msgs 2)).drop 1).toArray).map M.ext.toModel = _
    rw [hva]
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega), h0]; exact hdec
  have hhdr' : pre.headers[V.shard (rawAt msgs 2)]? = some hdr0 := by
    rw [hraw 2 (by omega)]; exact hhdr
  obtain ⟨hbal0, hsh0⟩ := hdl pre hdec' hpre
  obtain ⟨hmem, hoff, hsep, hpcs⟩ := (hsh0 (by omega) hdr0 hhdr' hsj).2 (by omega)
  -- Committed rows of the view and of the log.
  set comV := M.baseRows (comOf sys v msgs)
  have hr1 : comV proof.stage1Commit = M.baseRows (committedRow l_h) proof.stage1Commit :=
    baseRows_congrO M (hcomOf _ (.inl rfl))
  have hr2 : comV proof.stage2Commit = M.baseRows (committedRow l_h) proof.stage2Commit :=
    baseRows_congrO M (hcomOf _ (.inr (.inl hv2)))
  have hr3 : comV proof.quotientCommit = M.baseRows (committedRow l_h) proof.quotientCommit :=
    baseRows_congrO M (hcomOf _ (.inr (.inr (.inl hv3))))
  have hr4 : ∀ root, sys.preprocessedCommit = some root →
      comV root = M.baseRows (committedRow l_h) root := fun root hroot =>
    baseRows_congrO M (hcomOf _ (.inr (.inr (.inr hroot))))
  have hvs2 : v.stage2 = proof.stage2Commit := hv2.symm
  have hvq : v.quot = proof.quotientCommit := hv3.symm
  -- The opening protocol did not fail.
  have hlen' : msgs.length = 4 + (hsj.sup.params.rounds + 2) := by
    subst hsh hR; exact hlen
  have hnf : ¬ ClaimsFailJoint hsj.sup.params.ldt hsj.sup.params.shift θ
      (pcsMsg msgs hsj.sup 0).claims := by
    intro hfail
    have hgd := (pcsDoomedTensorJointJ_iffO M sys θ (n := hsj.sup.params.rounds + 2)
      (by rw [hlen']; omega)).mp (hpcs (by omega))
    refine not_grindDoomedTensorJoint_of_accepts _ hpow ?_ haccP hgd
    exact (congrArg (ClaimsFailJoint _ _ θ) (claimsOf_ungrind_pcsTTensor (msgs := msgs)
      (chals := chals) hsj.sup (hsj.sup.params.rounds + 1))).mpr hfail
  have hvals : valuesOf msgs = claimValues (openingClaims sys proof ζ) := by
    rw [valuesOf, hraw 4 (by omega), h4, extsOf_map_extT]
  have hcoms : v.commitments sys = (openingClaims sys proof ζ).map (·.commitment) := by
    rw [commitments_openingClaimsO sys proof ζ]
    unfold ShardView.commitments
    rw [hvs2, hvq]; rfl
  have hvsh : v.shape M sys = starkShape sys M.extData.d proof.active proof.logDegrees := rfl
  have hvζ : rep M v.ζ = ζ := by
    show rep M (tFieldAt chals 3) = ζ
    rw [hζ, hfield 3 (by omega)]; rfl
  have hnf' : ¬ ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ (hsh ▸ htwo))).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ (hsh ▸ htwo))).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ (hsh ▸ htwo))).claims
        (view M.toFieldModel sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaims sys proof ζ).map (·.commitment))
            (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))))
        comV) := by
    rw [claimPoints_openingClaims sys proof hshape, ← M.degree_eq, ← hvals, ← hcoms, ← hvζ]
    exact hnf
  have hoff' : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ) := by
    rw [eζ]; exact hoff
  obtain ⟨W₀, hW₀, hopen₀⟩ := exists_opensTo_of_not_claimsFailJoint (M := M) (com := comV) hfixed proof
    hshape ζ (hsh ▸ htwo) hfinal hθρ hoff' hnf'
  refine ⟨⟨W₀, ?_, hopen₀⟩, fun W hW hopen i hfi => ?_, ?_, fun h1 U hU hnb => ?_⟩
  · exact (inShardBall_congr hr1 hr2 hr3 hr4).mp hW₀
  · have hWV : InShardBall M sys comV v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
        v.quot θ (fun c => w12 c + qwOf M c) W := by
      rw [hvs2, hvq]; exact (inShardBall_congr hr1 hr2 hr3 hr4).mpr hW
    have hcf : v.CFailMem M sys (projShard12 M sys W) := by
      refine ⟨i, ?_⟩
      show CircCFail M sys proof.logDegrees (tFieldAt chals 0) (tFieldAt chals 1)
        (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) _ _
      rw [hvacc, hvaccs, ← eβ, ← eγ]
      exact hfi
    obtain ⟨i', hzi⟩ := hmem W hWV hcf
    refine not_circZFail_of_opensTo (M := M) proof β γ acc
      (Function.surjInv M.surj (answer fFS ms 2).field) ζ hc hz (hsh ▸ htwo) W hopen i' ?_
    have e : v.ζ = M.ext.toModel ζ := eζ.symm
    rw [eα, eβ, eγ, ← hvacc, ← hvaccs, ← e]
    exact hzi
  · intro U U' hU hU' heq
    exact hsep U U' ((inShardBall01_congr hr1 hr4).mpr hU) ((inShardBall01_congr hr1 hr4).mpr hU')
      (by have e : v.ζ = M.ext.toModel ζ := eζ.symm; rw [e]; exact heq)
  · rw [eβ, eγ]
    have hU' : InShardBall M sys (M.baseRows (comAt msgs 0)) proof.active proof.logDegrees
        proof.stage1Commit default default θ w01 U :=
      (inShardBall01_congr (baseRows_congrO M (hc0 _ (.inl rfl))).symm
        (fun root hroot => (baseRows_congrO M (hc0 _ (.inr hroot))).symm)).mp hU
    exact (hbal0 hdr0 h1).2 (by omega) U hU' hnb

/-- **The facts of one shard from a good log**, for the sponge transcript of `deriveSpongeA` and
the run of the opening verifier. -/
theorem shard_openTensorSpongeJ1_of_derive_verify (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1O M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensor M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoord sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (modelProof M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => view M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (messages sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParams M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ShardOpenFacts M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr proof
      (Function.surjInv M.surj (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 3).field)
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc ⊢
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensor (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood (sdoomedTensorJ1O_nil)
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_openTensorJ1_of_doomedL M sys θ B V hfixed hheightOk hlb hθρ
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans hdl
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nil hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) = messages sys.fri shape #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < numRounds sys.fri shape := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messages, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  rw [hcom_proj, hfield 3 (by omega)] at hres
  exact hres


/-- **The facts of one shard from a good log, with pruned Merkle paths.** -/
theorem shard_openTensorPrunedSpongeJ1 (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1O M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B pproof m0 mid) l₀ b l₁) (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ShardOpenFacts M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr pproof
      (Function.surjInv M.surj (answer (spongeToFS s₀ f) (fun j =>
        nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 3).field)
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
      (pproof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensor_pruned M sys (spongeToFS s₀ f) pproof m0 mid hshape β γ
      acc s hγ hs hcheck
  have hnextEq : nextMsgTensor (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensor_le M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParams M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsHashM s₀ M sys f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    rw [← hnextEq]
    exact shard_openTensorSpongeJ1_of_derive_verify s₀ M sys θ B V hfixed hheightOk hlb hθρ
      hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver hl₁ hdec
      hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc hcheckUnp

end Shard
/-! ## The batch of one shard -/

section Batch

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- A member of the ball with quotients that satisfies every constraint, in a shard whose
unbalanced stage-1 members have a non-zero balance polynomial at `β`, `γ` and whose lookup sums
pass the verifier's checks, has balanced lookup messages. -/
private theorem balanced_of_open {InputProof CommitProof : Type}
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D} {pre : BatchPreamble F D}
    {proof : Proof F EF D InputProof CommitProof} {claims : Array (Array F)}
    (hshape : Stark.shapeOk sys proof = true) (β γ : EF)
    (hclaims : (claimsAccumulator β γ claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (W : ShardTuple sys proof.active (fun c => w12 c + qwOf M c) K)
    (hW : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (fun c => w12 c + qwOf M c) W)
    (hok : ∀ i : Fin (activeIndices proof.active).length,
      ¬ CircCFail M sys proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (claimsAccumulator β γ claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel)
        ((activeIndices proof.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default))
          (projShard12 M sys W i)))
    (hbal : ∀ U : ShardTuple sys proof.active w01 K,
      InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit default default θ
        w01 U →
      ¬ Balanced (allTupleItems M sys pre
        ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U) →
      ((balPoly (allTupleItems M sys pre
        ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) :
    Balanced (allTupleItems M sys pre ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
      (projShard01 sys (projShard12 M sys W))) := by
  set V := projShard12 M sys W
  set U := projShard01 sys V
  have hVball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ w12 V :=
    inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hW
  have hUball0 : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ w01 U :=
    inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hVball
  have hUball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      default default θ w01 U :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp hUball0
  by_contra hnb
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal U hUball hnb)
  have hres := toModel_residual_of_shardTuple (M := M) (sys := sys)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    hplain h2 hshape rfl rfl htwo hclaims V hok
    (fun it hit => hne it (by
      rw [allTupleItems]
      exact List.mem_append_left _ hit))
  have hm : M.ext.toModel (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (pre.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres, ← hm, add_comm]
  exact hsumZero

/-- **The out-of-domain point of shard `0` of a batch**, as the verifier samples it against the
oracle `f`. -/
noncomputable def zetaOfBatchTensor (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : BAttemptPruned F EF D) : EF :=
  match a.proofs[0]? with
  | none => 0
  | some proof => Function.surjInv M.surj (answer (spongeToFS s₀ f) (fun j =>
      nextMsgTensor M sys (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble)
        [observeNat 0] j (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys
          (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble) [observeNat 0]) j)) 3).field

omit [DecidableEq F] [DecidableEq EF] in
private theorem array_eq_singleton_of_size_oneO {α : Type} {arr : Array α} {x : α}
    (hsz : arr.size = 1) (h0 : arr[0]? = some x) : arr = #[x] := by
  cases arr with
  | mk l =>
    cases l with
    | nil => cases hsz
    | cons a t =>
      cases t with
      | nil =>
        have hax : a = x := Option.some.inj h0
        subst hax; rfl
      | cons _ _ => cases hsz

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
private theorem sums_of_batchTensorPrunedAcceptsO {f : ∀ x, STAns F EF D K fslots slots width x}
    {a : BAttemptPruned F EF D} (hacc : batchTensorPrunedAccepts M sys f a = true) :
    a.preamble.headers.size ≠ 0 ∧
      (messagesAccumulator (batchLookupOfTensorPruned M sys f a).1
        (batchLookupOfTensorPruned M sys f a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true ∧
      (∀ (i : ℕ) (hdr : ShardHeader F D)
        (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
        a.preamble.headers[i]? = some hdr → a.proofs[i]? = some proof →
        (claimsAccumulator (batchLookupOfTensorPruned M sys f a).1
          (batchLookupOfTensorPruned M sys f a).2 hdr.claims).1 = true) ∧
      (a.proofs.foldl (fun total proof => total + Stark.residual proof)
        (messagesAccumulator (batchLookupOfTensorPruned M sys f a).1
          (batchLookupOfTensorPruned M sys f a).2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true := by
  simp only [batchTensorPrunedAccepts, Stark.verifyBatchTensor, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc
  refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensor, Bool.and_eq_true] at h
  exact h.2.1

/-- **The selection facts of an accepted one-shard batch in a good log** (binary folding): in a
log good for `sdoomedTensorJ1O`, an accepted batch within the bounds of one shard has, for its
header and proof, the facts `SingleShardOpenJ` under the committed rows of the log, at the
out-of-domain point `zetaOfBatchTensor` and the lookup challenges of the batch. -/
theorem verifyBatchTensorPrunedSpongeJ1O_good (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1O M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B (batchFirstMessage sys a.preamble)
      (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : BatchCoveredPruned B a) :
    ∀ hdr proof, a.preamble.headers[0]? = some hdr → a.proofs[0]? = some proof →
      SingleShardOpenJ M sys θ (M.baseRows (spongeCommittedRow l)) a.preamble hdr proof
        (zetaOfBatchTensor s₀ M sys f a)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) := by
  intro hdr proof hhdr hproof
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := sums_of_batchTensorPrunedAcceptsO M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall 0 hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have h0lt : 0 < B.shards := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[0]? = some proof := by
    rw [List.getElem?_take_of_lt h0lt, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorPrunedSponge s₀ M sys B _ _ 0 hout 0 hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat 0] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat 0]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat 0)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) 2)) = 0 :=
    batchVariant_shard M.base sys B hcast _ (Nat.zero_le _) _
  have hfacts := shard_openTensorPrunedSpongeJ1 s₀ M sys θ B (batchVariant sys B N) hfixed
    hheightOk hlb hθρ hgood hf proof (batchFirstMessage sys a.preamble) [observeNat 0] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck
  have hζ : zetaOfBatchTensor s₀ M sys f a = Function.surjInv M.surj (answer (spongeToFS s₀ f)
      (fun j => nextMsgTensor M sys (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble)
        [observeNat 0] j (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys
          (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble) [observeNat 0]) j)) 3).field := by
    unfold zetaOfBatchTensor; rw [hproof]
  rw [hζ]
  have hhdr1 : a.preamble.headers = #[hdr] :=
    array_eq_singleton_of_size_oneO (by have := hcov.shards; omega) hhdr
  have hproof1 : a.proofs = #[proof] :=
    array_eq_singleton_of_size_oneO (by have := hcov.shards; omega) hproof
  have hsumZero : M.ext.toModel (messagesAccumulator
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0 := by
    rw [hproof1] at hzero
    have hz : ((messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        Stark.residual proof == 0) = true := hzero
    rw [← M.ext.map_add]
    exact ((M.ext.beq_iff _ _).mp hz).trans M.ext.map_zero
  obtain ⟨hex, hok, hsep, hbal⟩ := hfacts
  refine ⟨hex, fun W hW hopen => ⟨hok W hW hopen, ?_⟩, hsep⟩
  obtain ⟨act, st1, logs, cl⟩ := hdr
  dsimp only at hactive hstage1 hlogs hbal hok hW hopen ⊢
  subst hactive hstage1 hlogs
  exact balanced_of_open M sys θ hplain h2 htwo hshape _ _ (hclaims 0 _ proof hhdr hproof) hmsgs
    hsumZero W hW (hok W hW hopen) (hbal hhdr1)

end Batch

end Cryptix.CertiFRI.Exec.Stark
