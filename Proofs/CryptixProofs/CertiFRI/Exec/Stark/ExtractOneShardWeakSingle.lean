import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAllSys
import CryptixProofs.CertiFRI.Exec.Stark.SingleMulti

/-!
# Opening-selected extraction for `shapeOkWith qlog` and single-proof verifiers

Extends the one-shard opening-selected ideal knowledge soundness theorems of
`Exec/Stark/ExtractOneShardAll.lean`, `Exec/Stark/ExtractOneShardAllMulti.lean`, and
`Exec/Stark/ExtractOneShardAllSys.lean` in two directions:

1. **Arbitrary quotient-domain bound `qlog` (`Stark.shapeOkWith qlog`)**, covering the weak
   verifiers (`qlog = fun _ => 0`) as well as the shipped verifiers (`qlog = quotientLog`).
   Because `Stark.shapeOkWith` only uses `sys.maxLogDegree` to bound `k` and `k + qlog c`,
   bumping `sys.maxLogDegree` by the maximum `quotientLog` across `sys.circuits` yields a system
   with identical circuits, commitments, and FRI parameters on which `shapeOk` holds; this
   immediately lifts `exists_opensTo_of_not_claimsFailJoint` to `shapeOkWith qlog`.
2. **Variable-arity single-proof verifiers** (`verifyTensorMultiArityPrunedSpongeAcceptsWith` and
   `singleTensorFixedMultiAcceptsWith`), instantiating `sdoomedTensorMultiJ1O` at
   `V = singleVariant sys B` and keying the generated-key family by `fixedKeyOfSingle`.

## Main results

* `exists_opensTo_of_not_claimsFailJointWith`: opening-selected Johnson decoding under `shapeOkWith`.
* `knowledge_tensorFixed_all_sqWith`, `knowledge_tensorSys_all_sqWith`: binary one-shard ideal
  knowledge soundness under `shapeOkWith qlog` (generated key and fixed key without fixed columns).
* `knowledge_tensorFixedMulti_all_sqWith`, `knowledge_tensorSysMulti_all_sqWith`: multi-arity
  one-shard ideal knowledge soundness under `shapeOkWith qlog`.
* `zetaOfSingleTensorMulti`, `zetaOfSingleTensorMulti_eq_mainChallenges`,
  `verifyTensorMultiArityPrunedSpongeJ1O_goodWith`: single-proof out-of-domain point and good-log
  selection facts.
* `knowledge_singleTensorFixedMulti_all_sqWith`, `knowledge_singleTensorSysMulti_all_sqWith`:
  multi-arity single-proof ideal knowledge soundness under `shapeOkWith qlog` (generated key and
  fixed key without fixed columns).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  projHashLog_append projHashLog_dlookup queryBound_mapHashToSponge run_mapHashToSponge
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Lifting `exists_opensTo_of_not_claimsFailJoint` to `shapeOkWith qlog` -/

section ShapeLift

/-- Upper bound on `quotientLog c` over `default` and every circuit in `sys.circuits`. -/
def maxQuotientLog (sys : System F D) : ℕ :=
  sys.circuits.foldl (fun m c => max m (quotientLog c)) (quotientLog (default : Circuit F))

/-- `sys` with `maxLogDegree` increased by `maxQuotientLog sys`, leaving all other fields
definitionally unchanged. -/
def bumpMaxLogDegree (sys : System F D) : System F D :=
  { sys with maxLogDegree := sys.maxLogDegree + maxQuotientLog sys }

private theorem foldl_max_ge_init {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun m x => max m (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact (Nat.le_max_left init (f a)).trans (ih _)

private theorem foldl_max_ge_mem {α : Type} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (init : ℕ) : f x ≤ l.foldl (fun m y => max m (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (Nat.le_max_right init (f x)).trans (foldl_max_ge_init f t _)
    · exact ih ht _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem quotientLog_getD_le_maxQuotientLog (sys : System F D) (ci : ℕ) :
    quotientLog (sys.circuits.getD ci default) ≤ maxQuotientLog sys := by
  unfold maxQuotientLog
  rw [← Array.foldl_toList, Array.getD_eq_getD_getElem?]
  cases h : sys.circuits[ci]? with
  | none =>
    simp only [Option.getD_none]
    exact foldl_max_ge_init quotientLog sys.circuits.toList _
  | some c =>
    simp only [Option.getD_some]
    exact foldl_max_ge_mem quotientLog (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)) _

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- Any proof passing `shapeOkWith qlog sys` passes `shapeOk (bumpMaxLogDegree sys)`. -/
theorem shapeOk_bumpMaxLogDegree_of_shapeOkWith {qlog : Circuit F → ℕ}
    {InputProof CommitProof : Type} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof}
    (h : shapeOkWith qlog sys proof = true) :
    shapeOk (bumpMaxLogDegree sys) proof = true := by
  change shapeOkWith quotientLog (bumpMaxLogDegree sys) proof = true
  unfold shapeOkWith at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun p hp => ?_⟩
  have h1 := h.2 p hp
  simp only [decide_eq_true_eq] at h1 ⊢
  obtain ⟨⟨⟨⟨⟨⟨hk, -⟩, hph⟩, h1o⟩, h2o⟩, hpre⟩, hqo⟩ := h1
  have hqle := quotientLog_getD_le_maxQuotientLog sys p.1
  exact ⟨⟨⟨⟨⟨⟨Nat.le_add_right_of_le hk, Nat.add_le_add hk hqle⟩, hph⟩, h1o⟩, h2o⟩, hpre⟩, hqo⟩

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **`exists_opensTo_of_not_claimsFailJoint` for `shapeOkWith qlog`**: identical statement with
`shapeOkWith qlog sys proof = true` in place of `shapeOk sys proof = true`. -/
theorem exists_opensTo_of_not_claimsFailJointWith {qlog : Circuit F → ℕ}
    {M : StarkModel F EF K} {sys : System F D} {com : Compiled.Committed K D}
    (hfixed : sys.FixedOk) {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof)
    (hshape : shapeOkWith qlog sys proof = true) (ζ : EF)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    {θ : ℝ} (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    (hoff : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hnf : ¬ ClaimsFailJoint
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaims sys proof ζ).map (·.commitment))
            (claimPoints (openingClaims sys proof ζ))
            (claimValues (openingClaims sys proof ζ))))
        com)) :
    ∃ W : ShardTuple sys proof.active (fun c => w12 c + qwOf M c) K,
      InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit θ (fun c => w12 c + qwOf M c) W ∧
      OpensTo M sys proof.active proof.logDegrees proof ζ W :=
  exists_opensTo_of_not_claimsFailJoint (sys := bumpMaxLogDegree sys) hfixed proof
    (shapeOk_bumpMaxLogDegree_of_shapeOkWith hshape) ζ htwo hfinal hθρ hoff hnf

end ShapeLift

/-! ## Shared helpers -/

section Helpers

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem commitments_openingClaimsWS {InputProof CommitProof : Type}
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof) (ζ : EF) :
    (openingClaims sys proof ζ).map (·.commitment) =
      #[proof.stage1Commit, proof.stage2Commit, proof.quotientCommit] ++
        match sys.preprocessedCommit with
        | some c => #[c]
        | none => #[] := by
  unfold openingClaims
  cases sys.preprocessedCommit <;> simp

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem baseRows_congrWS (M : StarkModel F EF K) {com com' : Compiled.Committed K D}
    {root : D} (h : com root = com' root) : M.baseRows com root = M.baseRows com' root := by
  funext dims i r
  unfold StarkModel.baseRows
  rw [h]

private theorem array_eq_singleton_of_size_oneWS {α : Type} {arr : Array α} {x : α}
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

omit [DecidableEq F] [DecidableEq EF] in
private theorem balanced_of_openWith {qlog : Circuit F → ℕ} {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D} {pre : BatchPreamble F D}
    {proof : Proof F EF D InputProof CommitProof} {claims : Array (Array F)}
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ : EF)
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
  have hres := toModel_residual_of_shardTupleWith (qlog := qlog) (M := M) (sys := sys)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    hplain h2 hshape rfl rfl htwo hclaims V hok
    (fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit))
  have hm : M.ext.toModel (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (pre.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres, ← hm, add_comm]
  exact hsumZero

end Helpers

/-! ## Binary one-shard opening extraction under `shapeOkWith qlog` -/

section BinaryWith

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
private theorem pcsDoomedTensorJointJ_iffWS {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} {n : ℕ}
    (hn : min (msgs.length - 4) (hs.sup.params.rounds + 2) = n) :
    PcsDoomedTensorJointJ θ msgs chals hs ↔
      grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) n
        (pcsTTensor msgs chals hs.sup n) := by
  subst hn; rfl

omit [DecidableEq F] [DecidableEq EF] in
/-- `shard_openTensorJ1_of_doomedL` for `shapeOkWith qlog`. -/
theorem shard_openTensorJ1_of_doomedLWith {qlog : Circuit F → ℕ} (V : Variant F EF D)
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
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    {ζ : EF}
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
    shard_pcsTTensor_of_checkWith (qlog := qlog) M sys hheightOk hlb hl₁ hcol hf_h hhash_eq proof
      mid hmid hsh htwo hR hlen hraw hans hc0 hc2 hc3 hcK hshape β γ acc s hβ hγ hζ h2 h3 h4 h5 hs
      hacc hcheck hrT hbF hidx hrun
  have hsh' : ∀ z, claimShape (openingClaims sys proof z) = shape := fun z => by
    rw [claimShape_openingClaimsWith (qlog := qlog) sys proof hshape z, ← M.degree_eq, ← hsh]
  have hshM : claimShape (openingClaims
      (InputProof := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      (CommitProof := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      sys proof ζ) = shape := hsh' ζ
  obtain ⟨hz, hc, -⟩ := checkAfterChallengesTensor_ufreeTensorWith (qlog := qlog) M fFS
    (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
    (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) sys proof hshape β γ acc hs h2 h3
    (by rw [← hζ]; exact h4)
    (fun i hi => by
      rw [← hζ, hshM] at hi
      rw [h5 i, messages_succ_of_ltT _ _ _ _ _ _ hi])
    (by
      rw [← hζ, hshM, h5, messages_of_gtT _ _ _ _ _ _ (Nat.lt_succ_self _)]) hcheck
  rw [← hζ] at hz hc
  have hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup :=
    fun m hm => hsj.sup.final m hm
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have eβ : M.ext.toModel β = tFieldAt chals 0 := by rw [hβ, hfield 0 (by omega)]; exact hrep _
  have eγ : M.ext.toModel γ = tFieldAt chals 1 := by rw [hγ, hfield 1 (by omega)]; exact hrep _
  have eζ : M.ext.toModel ζ = tFieldAt chals 3 := by rw [hζ, hfield 3 (by omega)]; exact hrep _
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
  set comV := M.baseRows (comOf sys v msgs)
  have hr1 : comV proof.stage1Commit = M.baseRows (committedRow l_h) proof.stage1Commit :=
    baseRows_congrWS M (hcomOf _ (.inl rfl))
  have hr2 : comV proof.stage2Commit = M.baseRows (committedRow l_h) proof.stage2Commit :=
    baseRows_congrWS M (hcomOf _ (.inr (.inl hv2)))
  have hr3 : comV proof.quotientCommit = M.baseRows (committedRow l_h) proof.quotientCommit :=
    baseRows_congrWS M (hcomOf _ (.inr (.inr (.inl hv3))))
  have hr4 : ∀ root, sys.preprocessedCommit = some root →
      comV root = M.baseRows (committedRow l_h) root := fun root hroot =>
    baseRows_congrWS M (hcomOf _ (.inr (.inr (.inr hroot))))
  have hvs2 : v.stage2 = proof.stage2Commit := hv2.symm
  have hvq : v.quot = proof.quotientCommit := hv3.symm
  have hlen' : msgs.length = 4 + (hsj.sup.params.rounds + 2) := by subst hsh hR; exact hlen
  have hnf : ¬ ClaimsFailJoint hsj.sup.params.ldt hsj.sup.params.shift θ
      (pcsMsg msgs hsj.sup 0).claims := by
    intro hfail
    have hgd := (pcsDoomedTensorJointJ_iffWS M sys θ (n := hsj.sup.params.rounds + 2)
      (by rw [hlen']; omega)).mp (hpcs (by omega))
    refine not_grindDoomedTensorJoint_of_accepts _ hpow ?_ haccP hgd
    exact (congrArg (ClaimsFailJoint _ _ θ) (claimsOf_ungrind_pcsTTensor (msgs := msgs)
      (chals := chals) hsj.sup (hsj.sup.params.rounds + 1))).mpr hfail
  have hvals : valuesOf msgs = claimValues (openingClaims sys proof ζ) := by
    rw [valuesOf, hraw 4 (by omega), h4, extsOf_map_extT]
  have hcoms : v.commitments sys = (openingClaims sys proof ζ).map (·.commitment) := by
    rw [commitments_openingClaimsWS sys proof ζ]
    unfold ShardView.commitments
    rw [hvs2, hvq]; rfl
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
    rw [claimPoints_openingClaimsWith (qlog := qlog) sys proof hshape, ← M.degree_eq, ← hvals,
      ← hcoms, ← hvζ]
    exact hnf
  have hoff' : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ) := by
    rw [eζ]; exact hoff
  obtain ⟨W₀, hW₀, hopen₀⟩ := exists_opensTo_of_not_claimsFailJointWith (qlog := qlog) (M := M)
    (com := comV) hfixed proof hshape ζ (hsh ▸ htwo) hfinal hθρ hoff' hnf'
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
      (inShardBall01_congr (baseRows_congrWS M (hc0 _ (.inl rfl))).symm
        (fun root hroot => (baseRows_congrWS M (hc0 _ (.inr hroot))).symm)).mp hU
    exact (hbal0 hdr0 h1).2 (by omega) U hU' hnb

/-- `shard_openTensorSpongeJ1_of_derive_verify` for `shapeOkWith qlog`. -/
theorem shard_openTensorSpongeJ1_of_derive_verifyWith {qlog : Circuit F → ℕ} (V : Variant F EF D)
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
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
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
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']; rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']; rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]; exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_openTensorJ1_of_doomedLWith (qlog := qlog) M sys θ B V hfixed hheightOk hlb
    hθρ (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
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

/-- `shard_openTensorPrunedSpongeJ1` for `shapeOkWith qlog`. -/
theorem shard_openTensorPrunedSpongeJ1With {qlog : Circuit F → ℕ} (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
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
    (hshape : Stark.shapeOkWith qlog sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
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
    unprune_of_checkAfterChallengesTensor_prunedWith (qlog := qlog) M sys (spongeToFS s₀ f) pproof
      m0 mid hshape β γ acc s hγ hs hcheck
  have hnextEq : nextMsgTensor (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    rcases j with _ | _ | _ | _ | _ | _ <;> rfl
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
    have hl'l : l' <+: l := hrestOut.prefix.trans (hver.prefix.trans hl₁)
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
    have hshapeU : Stark.shapeOkWith qlog sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    rw [← hnextEq]
    exact shard_openTensorSpongeJ1_of_derive_verifyWith (qlog := qlog) s₀ M sys θ B V hfixed
      hheightOk hlb hθρ hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder
      hrestOut.prefix hver hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s
      hβ hγ hs hacc hcheckUnp

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
private theorem sums_of_batchTensorPrunedAcceptsWithWS {qlog : Circuit F → ℕ}
    {f : ∀ x, STAns F EF D K fslots slots width x} {a : BAttemptPruned F EF D}
    (hacc : batchTensorPrunedAcceptsWith (qlog := qlog) M sys f a = true) :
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
  simp only [batchTensorPrunedAcceptsWith, Stark.verifyBatchTensorWith, Bool.and_eq_true,
    List.all_eq_true, bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc
  refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensorWith, Bool.and_eq_true] at h
  exact h.2.1

/-- `verifyBatchTensorPrunedSpongeJ1O_good` for `shapeOkWith qlog`. -/
theorem verifyBatchTensorPrunedSpongeJ1O_goodWith {qlog : Circuit F → ℕ}
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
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
    (hacc : batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ∀ hdr proof, a.preamble.headers[0]? = some hdr → a.proofs[0]? = some proof →
      SingleShardOpenJ M sys θ (M.baseRows (spongeCommittedRow l)) a.preamble hdr proof
        (zetaOfBatchTensor s₀ M sys f a)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) := by
  intro hdr proof hhdr hproof
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAcceptsWith (qlog := qlog) M sys hacc
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := sums_of_batchTensorPrunedAcceptsWithWS M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall 0 hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have h0lt : 0 < B.shards := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkSWith (qlog := qlog) sys B hshape' hactive' hlogs' (hcov.claims h hh).1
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
  have hfacts := shard_openTensorPrunedSpongeJ1With (qlog := qlog) s₀ M sys θ B
    (batchVariant sys B N) hfixed hheightOk hlb hθρ hgood hf proof
    (batchFirstMessage sys a.preamble) [observeNat 0] hm0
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
    array_eq_singleton_of_size_oneWS (by have := hcov.shards; omega) hhdr
  have hproof1 : a.proofs = #[proof] :=
    array_eq_singleton_of_size_oneWS (by have := hcov.shards; omega) hproof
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
  exact balanced_of_openWith (qlog := qlog) M sys θ hplain h2 htwo hshape _ _
    (hclaims 0 _ proof hhdr hproof) hmsgs hsumZero W hW (hok W hW hopen) (hbal hhdr1)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
private theorem oneShard_of_batchTensorPrunedAcceptsWith {qlog : Circuit F → ℕ}
    {f : ∀ x, STAns F EF D K fslots slots width x} {a : BAttemptPruned F EF D}
    (hshards1 : B.shards = 1)
    (hacc : batchTensorPrunedAcceptsWith (qlog := qlog) M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees := by
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAcceptsWith (qlog := qlog) M sys hacc
  obtain ⟨hne, -, -, -⟩ := sums_of_batchTensorPrunedAcceptsWithWS M sys hacc
  have h1 : a.preamble.headers.size = 1 := by have := hcov.shards; omega
  have h0h : 0 < a.preamble.headers.size := by omega
  have h0p : 0 < a.proofs.size := by omega
  set hdr := a.preamble.headers[0]
  set proof := a.proofs[0]
  have hh : a.preamble.headers[0]? = some hdr := Array.getElem?_eq_getElem h0h
  have hp : a.proofs[0]? = some proof := Array.getElem?_eq_getElem h0p
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 hdr proof hh hp
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hm => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hm
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hsh', ha', -, hl', -⟩ := hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkSWith (qlog := qlog) sys B hsh' ha' hl' (hcov.claims h hm).1
      (hcov.claims h hm).2
  exact ⟨hdr, proof, hh, hp, array_eq_singleton_of_size_oneWS h1 hh, hpre, hshape, hactive, hlogs⟩

/-- `OneShardAllValid` for `shapeOkWith qlog`. -/
def OneShardAllValidWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    tensorFixedAcceptsWith (qlog := qlog) s₀ M sys T f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.2.preamble.headers[0]? = some hdr ∧ a.2.proofs[0]? = some proof ∧
      a.2.preamble.headers = #[hdr] ∧ PreOk (sys.withFixedCommit a.1) B a.2.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof
          (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) f a.2) W) ∧
      ∀ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof
          (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) f a.2) W →
        OneShardFieldWitness M sys T a.2.preamble
            (oneShardTuple (sys.withFixedCommit a.1) hdr
              (projShard12 M (sys.withFixedCommit a.1) W)) ∧
          ∀ U : ShardTuple (sys.withFixedCommit a.1) hdr.active w01 K,
            InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l))
              hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval
                (M.ext.toModel (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) f a.2)) =
              (projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)
                i j).eval
                (M.ext.toModel (zetaOfBatchTensor s₀ M (sys.withFixedCommit a.1) f a.2))) →
            U = projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)

/-- `GoodValidU` for `shapeOkWith qlog`. -/
def GoodValidUWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidWith (qlog := qlog) s₀ M sys θ B T l a

/-- `knowledge_tensorFixed_all_sq` for `shapeOkWith qlog`. -/
theorem knowledge_tensorFixed_all_sqWith {qlog : Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D]
    (T : FixedTrace F) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAcceptsWith (qlog := qlog) s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1).2 ∧
          ¬ GoodValidUWith (qlog := qlog) s₀ M sys θ B T l (attempt out.1))
      (batchExperimentTensorFixed s₀ M sys T B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorJ1O (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys θ B N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorJ1OFam_le_sq M sys θ B N s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorFixed s₀ M sys T B hadv attempt)
      (queryBoundOn_batchExperimentTensorFixed s₀ M sys T B hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1
  set pa := (attempt a).2
  set sys' := sys.withFixedCommit d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorJ1OFam M sys θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  refine hnot ⟨hgood.2, fun f hf hacc0 => ?_⟩
  have hacc := hacc0
  simp only [tensorFixedAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorPrunedAcceptsWith (qlog := qlog) M sys' B hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensor_of_batchTensorPrunedAcceptsWith (qlog := qlog) M sys' hacc).2 0 hdr proof hh
      hp).2.2.1
  have hok' : HeaderOk sys' B hdr := hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorPrunedSpongeJ1O_goodWith (qlog := qlog) s₀ M sys' θ B
    hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood' hf
    pa hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys' (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys' (projShard12 M sys' W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys') hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOkWith (qlog := qlog) hshape hactive hlogs) htwoH hθ hWball i hfix _ hj)
    hcons hbal

/-- `OneShardAllValidSys` for `shapeOkWith qlog`. -/
def OneShardAllValidSysWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensor s₀ M sys f a) W) ∧
      ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensor s₀ M sys f a) W →
        OneShardFieldWitness M sys T a.preamble (oneShardTuple sys hdr (projShard12 M sys W)) ∧
          ∀ U : ShardTuple sys hdr.active w01 K,
            InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
              hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval (M.ext.toModel (zetaOfBatchTensor s₀ M sys f a)) =
              (projShard01 sys (projShard12 M sys W) i j).eval
                (M.ext.toModel (zetaOfBatchTensor s₀ M sys f a))) →
            U = projShard01 sys (projShard12 M sys W)

/-- `GoodValidUSys` for `shapeOkWith qlog`. -/
def GoodValidUSysWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidSysWith (qlog := qlog) s₀ M sys θ B T l a

/-- `knowledge_tensorSys_all_sq` for `shapeOkWith qlog`. -/
theorem knowledge_tensorSys_all_sqWith {qlog : Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D]
    (T : FixedTrace F) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ GoodValidUSysWith (qlog := qlog) s₀ M sys θ B T l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorJ1O M sys (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
          hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt)
      (queryBoundOn_batchExperimentTensorStarkPrunedSponge s₀ M sys B IsSqueezeQ hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set pa := attempt a
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre, -, -, -⟩ :=
    oneShard_of_batchTensorPrunedAcceptsWith (qlog := qlog) M sys B hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensor_of_batchTensorPrunedAcceptsWith (qlog := qlog) M sys hacc).2 0 hdr proof hh
      hp).2.2.1
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorPrunedSpongeJ1O_goodWith (qlog := qlog) s₀ M sys θ B
    hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1 hN hcast hlb hθρ hgood
    hf pa hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre, hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys (projShard12 M sys W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys) hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => by
      have hnone : sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none = none := by
        rw [Array.getD_eq_getD_getElem?]
        rcases hg : sys.preprocessedIndices[(activeIndices hdr.active)[i]]? with _ | slot
        · rfl
        · obtain ⟨hk, hval⟩ := Array.getElem?_eq_some_iff.mp hg
          have h := Array.all_eq_true.mp hnf _ hk
          rw [hval] at h
          exact Option.isNone_iff_eq_none.mp h
      have hw0 : (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth = 0 :=
        hfixed _ (by rw [hnone]; rfl)
      omega)
    hcons hbal

end BinaryWith

/-! ## Multi-arity one-shard opening extraction under `shapeOkWith qlog` (batch and single) -/

section MultiWith

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
private theorem pcsDoomedTensorMultiJointJ_iffWS {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)} {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiJointJ θ msgs chals hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift
          (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries) n
        (pcsTTensorMulti msgs chals hs.sup hcap n) := by
  subst hn; rfl

omit [DecidableEq F] [DecidableEq EF] in
private theorem claimsOf_ungrind_pcsTTensorMultiWS {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)} {v : ShardView F EF D K}
    (hs : Supported M sys 1 v) :
    ∀ k, claimsOf (ungrind (pcsTTensorMulti msgs chals hs hcap (k + 1))) =
      (pcsMsgMulti msgs hs hcap 0).claims
  | 0 => rfl
  | k + 1 => claimsOf_ungrind_pcsTTensorMultiWS hs k

omit [DecidableEq F] [DecidableEq EF] in
/-- `shard_openTensorMultiJ1_of_doomedL` for `shapeOkWith qlog`. -/
theorem shard_openTensorMultiJ1_of_doomedLWith {qlog : Circuit F → ℕ} (V : Variant F EF D)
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
    {R : ℕ} (hR : R = (scheduleOfShape sys.fri shape).length)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw : ∀ j < msgs.length, rawAt msgs j = ms j)
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms j)
    (hdl : sdoomedTensorMultiJ1O M sys hcap V θ B msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    {ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 0).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 1).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 3).field) (h0 : ms 0 = m0)
    (h2 : ms 2 = .ext γ :: (mid ++ secondMessage proof))
    (h3 : ms 3 = [.digest proof.quotientCommit])
    (h4 : ms 4 = (claimValues (openingClaims sys proof ζ)).toList.map .ext)
    (h5 : ∀ j, ms (5 + j) =
      messagesMulti sys.fri (scheduleOfShape sys.fri shape) #[] #[] #[] proof.openingProof (j + 1))
    (hs : UAtTensor ms s 2 (.ext γ :: mid) false 0 0) (hacc : acc = (claimsAccumulator β γ claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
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
    (hrun : Outcome ((modelParamsMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape))
      (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaims sys proof ζ).map (·.commitment)) (claimPoints (openingClaims sys proof ζ))
          (claimValues (openingClaims sys proof ζ)) proof.openingProof j)) rT bF idx) l_h' b l_h₁) :
    ShardOpenFacts M sys θ (M.baseRows (committedRow l_h)) pre
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ proof ζ
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨hsj, hv2, hv3, hva, hcomOf, -, hpow, haccP⟩ :=
    shard_pcsTTensorMulti_of_checkWith (qlog := qlog) M sys hcap hheightOk hlb hl₁ hcol hf_h
      hhash_eq proof mid hmid hsh htwo hR hlen hraw hans hc0 hc2 hc3 hcK hshape β γ acc s hβ hγ hζ
      h2 h3 h4 h5 hs hacc hcheck hrT hbF hidx hrun
  have hsh' : ∀ z, claimShape (openingClaims sys proof z) = shape := fun z => by
    rw [claimShape_openingClaimsWith (qlog := qlog) sys proof hshape z, ← M.degree_eq, ← hsh]
  have hshM : claimShape (openingClaims
      (InputProof := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      (CommitProof := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      sys proof ζ) = shape := hsh' ζ
  obtain ⟨hz, hc, -⟩ := checkAfterChallengesTensorMultiArity_ufreeTensorWith (qlog := qlog) M fFS
    (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
    (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) sys proof hshape β γ acc hs h2 h3
    (by rw [← hζ]; exact h4)
    (fun i hi => by
      rw [← hζ, hshM] at hi
      rw [h5 i, messagesMulti_succ_of_lt _ _ _ _ _ _ hi])
    (by
      rw [← hζ, hshM, h5, messagesMulti_of_gt _ _ _ _ _ _ (Nat.lt_succ_self _)]) hcheck
  rw [← hζ] at hz hc
  have hfinal : ∀ m ∈ (starkShape sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup :=
    fun m hm => hsj.sup.final m hm
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have eβ : M.ext.toModel β = tFieldAt chals 0 := by rw [hβ, hfield 0 (by omega)]; exact hrep _
  have eγ : M.ext.toModel γ = tFieldAt chals 1 := by rw [hγ, hfield 1 (by omega)]; exact hrep _
  have eζ : M.ext.toModel ζ = tFieldAt chals 3 := by rw [hζ, hfield 3 (by omega)]; exact hrep _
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
  set comV := M.baseRows (comOf sys v msgs)
  have hr1 : comV proof.stage1Commit = M.baseRows (committedRow l_h) proof.stage1Commit :=
    baseRows_congrWS M (hcomOf _ (.inl rfl))
  have hr2 : comV proof.stage2Commit = M.baseRows (committedRow l_h) proof.stage2Commit :=
    baseRows_congrWS M (hcomOf _ (.inr (.inl hv2)))
  have hr3 : comV proof.quotientCommit = M.baseRows (committedRow l_h) proof.quotientCommit :=
    baseRows_congrWS M (hcomOf _ (.inr (.inr (.inl hv3))))
  have hr4 : ∀ root, sys.preprocessedCommit = some root →
      comV root = M.baseRows (committedRow l_h) root := fun root hroot =>
    baseRows_congrWS M (hcomOf _ (.inr (.inr (.inr hroot))))
  have hvs2 : v.stage2 = proof.stage2Commit := hv2.symm
  have hvq : v.quot = proof.quotientCommit := hv3.symm
  have hlen' : msgs.length = 4 + ((hsj.sup.paramsMulti hcap).rounds + 2) := by
    subst hsh hR; exact hlen
  have hnfM : ¬ ClaimsFailJointMulti (hsj.sup.paramsMulti hcap).ldt
      (hsj.sup.paramsMulti hcap).shift θ (pcsMsgMulti msgs hsj.sup hcap 0).claims := by
    intro hfail
    have hgd := (pcsDoomedTensorMultiJointJ_iffWS M sys hcap θ
      (n := (hsj.sup.paramsMulti hcap).rounds + 2) (by rw [hlen']; omega)).mp (hpcs (by omega))
    refine not_grindDoomedTensorMultiJoint_of_accepts _ hpow ?_ haccP hgd
    exact (congrArg (ClaimsFailJointMulti _ _ θ) (claimsOf_ungrind_pcsTTensorMultiWS M sys hcap
      (msgs := msgs) (chals := chals) hsj.sup ((hsj.sup.paramsMulti hcap).rounds + 1))).mpr hfail
  have hfl : (v.shape M sys).flatten ≠ [] := by
    have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
      have h := hshape
      simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
    exact starkShape_flatten_ne_nil sys M.extData.d hact_ne proof.logDegrees
  have hnf : ¬ ClaimsFailJoint hsj.sup.params.ldt hsj.sup.params.shift θ
      (pcsMsg msgs hsj.sup 0).claims :=
    not_claimsFailJoint_pcsMsg_of_not_claimsFailJointMulti hcap hsj hfl hnfM
  have hvals : valuesOf msgs = claimValues (openingClaims sys proof ζ) := by
    rw [valuesOf, hraw 4 (by omega), h4, extsOf_map_extT]
  have hcoms : v.commitments sys = (openingClaims sys proof ζ).map (·.commitment) := by
    rw [commitments_openingClaimsWS sys proof ζ]
    unfold ShardView.commitments
    rw [hvs2, hvq]; rfl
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
    rw [claimPoints_openingClaimsWith (qlog := qlog) sys proof hshape, ← M.degree_eq, ← hvals,
      ← hcoms, ← hvζ]
    exact hnf
  have hoff' : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ) := by
    rw [eζ]; exact hoff
  obtain ⟨W₀, hW₀, hopen₀⟩ := exists_opensTo_of_not_claimsFailJointWith (qlog := qlog) (M := M)
    (com := comV) hfixed proof hshape ζ (hsh ▸ htwo) hfinal hθρ hoff' hnf'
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
      (inShardBall01_congr (baseRows_congrWS M (hc0 _ (.inl rfl))).symm
        (fun root hroot => (baseRows_congrWS M (hc0 _ (.inr hroot))).symm)).mp hU
    exact (hbal0 hdr0 h1).2 (by omega) U hU' hnb

/-- `shard_openTensorMultiSpongeJ1_of_derive_verify` for `shapeOkWith qlog`. -/
theorem shard_openTensorMultiSpongeJ1_of_derive_verifyWith {qlog : Circuit F → ℕ}
    (V : Variant F EF D) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1O M sys hcap V θ B) s₀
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
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMulti M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoordMulti sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)))
      (modelProofMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (messagesMulti sys.fri
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ShardOpenFacts M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr proof
      (Function.surjInv M.surj (answer (spongeToFS s₀ f) (fun j =>
        nextMsgTensorMulti M sys proof m0 mid j
          (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 3).field)
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc ⊢
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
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
  have hdl := doomedL_of_goodLogSponge hgood (sdoomedTensorMultiJ1O_nil)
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
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']; rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']; rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]; exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_openTensorMultiJ1_of_doomedLWith (qlog := qlog) M sys hcap θ B V hfixed
    hheightOk hlb hθρ (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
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
      have hms : ms (4 + (k + 1)) =
          messagesMulti sys.fri arities #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < arities.length := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messagesMulti, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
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

/-- `shard_openTensorMultiPrunedSpongeJ1` for `shapeOkWith qlog`. -/
theorem shard_openTensorMultiPrunedSpongeJ1With {qlog : Circuit F → ℕ} (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1O M sys hcap V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 mid) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOkWith qlog sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ShardOpenFacts M sys θ (M.baseRows (spongeCommittedRow l)) pre hdr pproof
      (Function.surjInv M.surj (answer (spongeToFS s₀ f) (fun j =>
        nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 3).field)
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
      (pproof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_prunedWith (qlog := qlog) M sys hcap
      (spongeToFS s₀ f) pproof m0 mid hshape β γ acc s hγ hs hcheck
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    rcases j with _ | _ | _ | _ | _ | _ <;> rfl
  unfold shardCompTensorMultiPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := hrestOut.prefix.trans (hver.prefix.trans hl₁)
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOkWith qlog sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    rw [← hnextEq]
    exact shard_openTensorMultiSpongeJ1_of_derive_verifyWith (qlog := qlog) s₀ M sys hcap θ B V
      hfixed hheightOk hlb hθρ hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder
      hrestOut.prefix hver hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s
      hβ hγ hs hacc hcheckUnp

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
private theorem sums_of_batchTensorMultiPrunedAcceptsWithWS {qlog : Circuit F → ℕ}
    {f : ∀ x, STAns F EF D K fslots slots width x} {a : BAttemptPruned F EF D}
    (hacc : batchTensorMultiArityPrunedAcceptsWith (qlog := qlog) M sys f a = true) :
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
  simp only [batchTensorMultiArityPrunedAcceptsWith, Stark.verifyBatchTensorMultiArityWith,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc
  refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensorMultiArityWith, Bool.and_eq_true] at h
  exact h.2.1

/-- `verifyBatchTensorMultiArityPrunedSpongeJ1O_good` for `shapeOkWith qlog`. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJ1O_goodWith {qlog : Circuit F → ℕ}
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1O M sys hcap (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ∀ hdr proof, a.preamble.headers[0]? = some hdr → a.proofs[0]? = some proof →
      SingleShardOpenJ M sys θ (M.baseRows (spongeCommittedRow l)) a.preamble hdr proof
        (zetaOfBatchTensorMulti s₀ M sys f a)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) := by
  intro hdr proof hhdr hproof
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAcceptsWith (qlog := qlog) M sys hacc
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := sums_of_batchTensorMultiPrunedAcceptsWithWS M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall 0 hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have h0lt : 0 < B.shards := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkSWith (qlog := qlog) sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[0]? = some proof := by
    rw [List.getElem?_take_of_lt h0lt, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorMultiPrunedSponge s₀ M sys hcap B _ _ 0 hout 0 hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat 0] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat 0]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat 0)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat 0] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat 0]) 2)) = 0 :=
    batchVariant_shard M.base sys B hcast _ (Nat.zero_le _) _
  have hfacts := shard_openTensorMultiPrunedSpongeJ1With (qlog := qlog) s₀ M sys hcap θ B
    (batchVariant sys B N) hfixed hheightOk hlb hθρ hgood hf proof
    (batchFirstMessage sys a.preamble) [observeNat 0] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck
  have hζ : zetaOfBatchTensorMulti s₀ M sys f a = Function.surjInv M.surj (answer (spongeToFS s₀ f)
      (fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble)
        [observeNat 0] j (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys
          (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble) [observeNat 0]) j)) 3).field := by
    unfold zetaOfBatchTensorMulti; rw [hproof]
  rw [hζ]
  have hhdr1 : a.preamble.headers = #[hdr] :=
    array_eq_singleton_of_size_oneWS (by have := hcov.shards; omega) hhdr
  have hproof1 : a.proofs = #[proof] :=
    array_eq_singleton_of_size_oneWS (by have := hcov.shards; omega) hproof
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
  exact balanced_of_openWith (qlog := qlog) M sys θ hplain h2 htwo hshape _ _
    (hclaims 0 _ proof hhdr hproof) hmsgs hsumZero W hW (hok W hW hopen) (hbal hhdr1)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
private theorem oneShard_of_batchTensorMultiArityPrunedAcceptsWith {qlog : Circuit F → ℕ}
    {f : ∀ x, STAns F EF D K fslots slots width x} {a : BAttemptPruned F EF D}
    (hshards1 : B.shards = 1)
    (hacc : batchTensorMultiArityPrunedAcceptsWith (qlog := qlog) M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees := by
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAcceptsWith (qlog := qlog) M sys hacc
  obtain ⟨hne, -, -, -⟩ := sums_of_batchTensorMultiPrunedAcceptsWithWS M sys hacc
  have h1 : a.preamble.headers.size = 1 := by have := hcov.shards; omega
  have h0h : 0 < a.preamble.headers.size := by omega
  have h0p : 0 < a.proofs.size := by omega
  set hdr := a.preamble.headers[0]
  set proof := a.proofs[0]
  have hh : a.preamble.headers[0]? = some hdr := Array.getElem?_eq_getElem h0h
  have hp : a.proofs[0]? = some proof := Array.getElem?_eq_getElem h0p
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 hdr proof hh hp
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hm => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hm
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hsh', ha', -, hl', -⟩ := hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkSWith (qlog := qlog) sys B hsh' ha' hl' (hcov.claims h hm).1
      (hcov.claims h hm).2
  exact ⟨hdr, proof, hh, hp, array_eq_singleton_of_size_oneWS h1 hh, hpre, hshape, hactive, hlogs⟩

/-- `OneShardAllValidMulti` for `shapeOkWith qlog`. -/
def OneShardAllValidMultiWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    tensorFixedMultiAcceptsWith (qlog := qlog) s₀ M sys T f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.2.preamble.headers[0]? = some hdr ∧ a.2.proofs[0]? = some proof ∧
      a.2.preamble.headers = #[hdr] ∧ PreOk (sys.withFixedCommit a.1) B a.2.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof
          (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) W) ∧
      ∀ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof
          (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) W →
        OneShardFieldWitness M sys T a.2.preamble
            (oneShardTuple (sys.withFixedCommit a.1) hdr
              (projShard12 M (sys.withFixedCommit a.1) W)) ∧
          ∀ U : ShardTuple (sys.withFixedCommit a.1) hdr.active w01 K,
            InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l))
              hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval
                (M.ext.toModel (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2)) =
              (projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)
                i j).eval
                (M.ext.toModel (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2))) →
            U = projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)

/-- `GoodValidUMulti` for `shapeOkWith qlog`. -/
def GoodValidUMultiWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidMultiWith (qlog := qlog) s₀ M sys θ B T l a

/-- `knowledge_tensorFixedMulti_all_sq` for `shapeOkWith qlog`. -/
theorem knowledge_tensorFixedMulti_all_sqWith {qlog : Circuit F → ℕ} [Fintype K] [Fintype D]
    [Nonempty D] (T : FixedTrace F) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAcceptsWith (qlog := qlog) s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1).2 ∧
          ¬ GoodValidUMultiWith (qlog := qlog) s₀ M sys θ B T l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1O (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiJ1OFam_le_sq M sys hcap θ B N s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiFixed s₀ M sys T hcap B hadv attempt)
      (queryBoundOn_batchExperimentTensorMultiFixed s₀ M sys T hcap B hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1
  set pa := (attempt a).2
  set sys' := sys.withFixedCommit d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1OFam M sys hcap θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  refine hnot ⟨hgood.2, fun f hf hacc0 => ?_⟩
  have hacc := hacc0
  simp only [tensorFixedMultiAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAcceptsWith (qlog := qlog) M sys' B hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensorMultiArity_of_batchPrunedAcceptsWith (qlog := qlog) M sys' hacc).2 0 hdr proof
      hh hp).2.2.1
  have hok' : HeaderOk sys' B hdr := hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorMultiArityPrunedSpongeJ1O_goodWith (qlog := qlog)
    s₀ M sys' hcap θ B hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood' hf
    pa hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys' (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys' (projShard12 M sys' W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys') hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOkWith (qlog := qlog) hshape hactive hlogs) htwoH hθ hWball i hfix _ hj)
    hcons hbal

/-- `OneShardAllValidSysMulti` for `shapeOkWith qlog`. -/
def OneShardAllValidSysMultiWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensorMulti s₀ M sys f a) W) ∧
      ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensorMulti s₀ M sys f a) W →
        OneShardFieldWitness M sys T a.preamble (oneShardTuple sys hdr (projShard12 M sys W)) ∧
          ∀ U : ShardTuple sys hdr.active w01 K,
            InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
              hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval (M.ext.toModel (zetaOfBatchTensorMulti s₀ M sys f a)) =
              (projShard01 sys (projShard12 M sys W) i j).eval
                (M.ext.toModel (zetaOfBatchTensorMulti s₀ M sys f a))) →
            U = projShard01 sys (projShard12 M sys W)

/-- `GoodValidUSysMulti` for `shapeOkWith qlog`. -/
def GoodValidUSysMultiWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidSysMultiWith (qlog := qlog) s₀ M sys θ B T l a

/-- `knowledge_tensorSysMulti_all_sq` for `shapeOkWith qlog`. -/
theorem knowledge_tensorSysMulti_all_sqWith {qlog : Circuit F → ℕ} [Fintype K] [Fintype D]
    [Nonempty D] (T : FixedTrace F) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ GoodValidUSysMultiWith (qlog := qlog) s₀ M sys θ B T l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorMultiJ1O M sys hcap (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
          hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt)
      (queryBoundOn_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B IsSqueezeQ hadvS
        attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set pa := attempt a
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre, -, -, -⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAcceptsWith (qlog := qlog) M sys B hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensorMultiArity_of_batchPrunedAcceptsWith (qlog := qlog) M sys hacc).2 0 hdr proof hh
      hp).2.2.1
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorMultiArityPrunedSpongeJ1O_goodWith (qlog := qlog)
    s₀ M sys hcap θ B hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1 hN
    hcast hlb hθρ hgood hf pa hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre, hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys (projShard12 M sys W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys) hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => by
      have hnone : sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none = none := by
        rw [Array.getD_eq_getD_getElem?]
        rcases hg : sys.preprocessedIndices[(activeIndices hdr.active)[i]]? with _ | slot
        · rfl
        · obtain ⟨hk, hval⟩ := Array.getElem?_eq_some_iff.mp hg
          have h := Array.all_eq_true.mp hnf _ hk
          rw [hval] at h
          exact Option.isNone_iff_eq_none.mp h
      have hw0 : (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth = 0 :=
        hfixed _ (by rw [hnone]; rfl)
      omega)
    hcons hbal

/-! ## Multi-arity single-proof opening extraction under `shapeOkWith qlog` -/

/-- **The out-of-domain point of a single proof**, as the variable-arity single-proof verifier
samples it against the oracle `f`. -/
noncomputable def zetaOfSingleTensorMulti (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : SAttemptPruned F EF D) : EF :=
  Function.surjInv M.surj (answer (spongeToFS s₀ f) (fun j =>
    nextMsgTensorMulti M sys (a.proof.withPaths #[] #[]) (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys
        (a.proof.withPaths #[] #[]) (firstMessage sys a.proof a.claims) []) j)) 3).field

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The out-of-domain point of a single proof** equals the `ζ` of `mainChallenges` under the
ideal challenger after the lookup challenges of the single proof. -/
theorem zetaOfSingleTensorMulti_eq_mainChallenges
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) :
    zetaOfSingleTensorMulti s₀ M sys f a =
      (mainChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
        (lookupChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
          ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
            (firstMessage sys a.proof a.claims))).2.2 a.proof).zeta := by
  set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width) M sys
    (a.proof.withPaths #[] #[]) (firstMessage sys a.proof a.claims) []
  set ms := fun j => next j (fsTranscriptA (spongeToFS s₀ f) next j)
  have a0 : UAtTensor ms ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll
      UStateTensor.init (firstMessage sys a.proof a.claims)) 0
      (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨-, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims) (ms := ms) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hlast := tLastField_fsTranscriptA (spongeToFS s₀ f) next
  have h2 : ms 2 = [Observation.ext (lookupChallenges (uChallengerTensor (spongeToFS s₀ f)
      M.toFieldModel) ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll
        UStateTensor.init (firstMessage sys a.proof a.claims))).2.1] ++
      secondMessage a.proof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA (spongeToFS s₀ f) next 2))) ::
      ([] ++ secondMessage (a.proof.withPaths #[] #[])) = _
    rw [hlast 1, hγ]; rfl
  have h3 : ms (2 + 1) = [.digest a.proof.quotientCommit] := rfl
  obtain ⟨-, hζ, -⟩ := mainChallenges_ufree M (spongeToFS s₀ f) a.proof hs h2 h3
  exact hζ.symm

/-- **The selection facts of an accepted single proof in a good log** (variable-arity folding,
for any `qlog`). -/
theorem verifyTensorMultiArityPrunedSpongeJ1O_goodWith {qlog : Circuit F → ℕ}
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1O M sys hcap (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true)
    (hcov : CoveredPruned B a) :
    SingleShardOpenJ M sys θ (M.baseRows (spongeCommittedRow l)) a.preamble
      ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ a.proof
      (zetaOfSingleTensorMulti s₀ M sys f a)
      (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
      (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
      (M.ext.toModel (claimsAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 a.claims).2)
      (a.proof.intermediateAccumulators.map M.ext.toModel) := by
  simp only [verifyTensorMultiArityPrunedSpongeAcceptsWith, verifyTensorMultiArityPrunedAcceptsWith,
    Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, hres⟩, hclaims, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkSWith (qlog := qlog) sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hfacts := shard_openTensorMultiPrunedSpongeJ1With (qlog := qlog) s₀ M sys hcap θ B
    (singleVariant sys B) hfixed hheightOk hlb hθρ hgood hf a.proof
    (firstMessage sys a.proof a.claims) [] hm0 (fun o ho => absurd ho List.not_mem_nil) hout
    (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck
  have hsumZero : M.ext.toModel (messagesAccumulator
      (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual a.proof) = 0 := by
    have hmsg0 : (messagesAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
    rw [hmsg0, M.ext.map_zero, zero_add]
    exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
  obtain ⟨hex, hok, hsep, hbal⟩ := hfacts
  refine ⟨hex, fun W hW hopen => ⟨hok W hW hopen, ?_⟩, hsep⟩
  exact balanced_of_openWith (qlog := qlog) M sys θ hplain h2 htwo hshape _ _ hclaims rfl hsumZero
    W hW (hok W hW hopen) (hbal rfl)

/-- Keyed family of refined opening-selected single-proof state functions. -/
def sdoomedTensorMultiJ1OFamS (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1O M (sys.withFixedCommit d) hcap (singleVariant (sys.withFixedCommit d) B)
    θ B msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- The single-proof opening-selected state functions are keyed by `fixedKeyOfSingle`. -/
theorem keyedFamily_sdoomedTensorMultiJ1OFamS :
    KeyedFamily (sdoomedTensorMultiJ1OFamS (fslots := fslots) (slots := slots) (width := width)
      M sys hcap θ B) (fixedKeyOfSingle (EF := EF) sys) where
  nil := fixedKeyOfSingle_nil sys
  vacuous _ _ _ hk := fun _ hdec _ => absurd (fixedKeyOfSingle_of_dec0 sys B hdec) hk

/-- Bad logs of the opening-selected single-proof family, charging squeeze queries. -/
theorem prob_not_goodLogTensorMultiJ1OFamS_le_sq [Fintype K] [Fintype D] [Nonempty D]
    (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedTensorMultiJ1OFamS M sys hcap θ B)) s₀ r l)
      c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorMultiJ1OFamS M sys hcap θ B) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1O (sys := sys.withFixedCommit d) (hcap := hcap) hheightOk
          htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m
          hd).mono_right (hε msgs.length))
    hc hcs

/-- Every member of the shard ball opening to an accepted single proof is a valid witness with
unique stage-1 projection, for generated keys under `shapeOkWith qlog`. -/
def SingleAllValidMultiWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × SAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ M sys T f a = true →
    let hdr : ShardHeader F D :=
      ⟨a.2.proof.active, a.2.proof.stage1Commit, a.2.proof.logDegrees, a.2.claims⟩
    PreOk (sys.withFixedCommit a.1) B a.2.preamble ∧
      (∃ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit a.2.proof.stage2Commit a.2.proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees a.2.proof
          (zetaOfSingleTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) W) ∧
      ∀ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit a.2.proof.stage2Commit a.2.proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees a.2.proof
          (zetaOfSingleTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) W →
        OneShardFieldWitness M sys T a.2.preamble
            (oneShardTuple (sys.withFixedCommit a.1) hdr
              (projShard12 M (sys.withFixedCommit a.1) W)) ∧
          ∀ U : ShardTuple (sys.withFixedCommit a.1) hdr.active w01 K,
            InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l))
              hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval
                (M.ext.toModel (zetaOfSingleTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2)) =
              (projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)
                i j).eval
                (M.ext.toModel (zetaOfSingleTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2))) →
            U = projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)

/-- Good log for single-proof extraction with generated keys. -/
def GoodValidSingleUWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × SAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    SingleAllValidMultiWith (qlog := qlog) s₀ M sys θ B T l a

/-- **Ideal knowledge soundness of the variable-arity single-proof verifier for generated keys**
under `shapeOkWith qlog`. -/
theorem knowledge_singleTensorFixedMulti_all_sqWith {qlog : Circuit F → ℕ} [Fintype K] [Fintype D]
    [Nonempty D] (T : FixedTrace F) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ M sys T f (attempt out.1) = true) ∧
          CoveredPruned B (attempt out.1).2 ∧
          ¬ GoodValidSingleUWith (qlog := qlog) s₀ M sys θ B T l (attempt out.1))
      (experimentTensorMultiFixedSingle s₀ M sys T hcap B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1OFamS (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiJ1OFamS_le_sq s₀ M sys hcap θ B
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiFixedSingle s₀ M sys T hcap B hadv attempt)
      (queryBoundOn_experimentTensorMultiFixedSingle s₀ M sys T hcap B hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1
  set pa := (attempt a).2
  set sys' := sys.withFixedCommit d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1OFamS M sys hcap θ B d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  refine hnot ⟨hgood.2, fun f hf hacc0 => ?_⟩
  have hacc := hacc0
  simp only [singleTensorFixedMultiAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hshape : Stark.shapeOkWith qlog sys' pa.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAcceptsWith, verifyTensorMultiArityPrunedAcceptsWith,
      Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at hacc
    exact hacc.1.1
  have hhdr : HeaderOk sys' B
      ⟨pa.proof.active, pa.proof.stage1Commit, pa.proof.logDegrees, pa.claims⟩ :=
    headerOk_of_shapeOkSWith (qlog := qlog) sys' B hshape hcov.claims hcov.claim_len
  have hpre' : PreOk sys' B pa.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d pa.proof.active pa.proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hhdr).trans htwo
  obtain ⟨hex1, hok, hsep⟩ := verifyTensorMultiArityPrunedSpongeJ1O_goodWith (qlog := qlog)
    s₀ M sys' hcap θ B hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood' hf
    pa hcomp hacc hcov
  refine ⟨hpre', hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys' (M.baseRows (spongeCommittedRow l)) pa.proof.active
      pa.proof.logDegrees pa.proof.stage1Commit default default θ w01
      (projShard01 sys' (projShard12 M sys' W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys')
    (hdr := ⟨pa.proof.active, pa.proof.stage1Commit, pa.proof.logDegrees, pa.claims⟩) rfl
    (fun i j => hWball.1 i _)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOkWith (qlog := qlog) hshape rfl rfl) htwoH hθ hWball i hfix _ hj)
    hcons hbal

/-- Every member of the shard ball opening to an accepted single proof is a valid witness with
unique stage-1 projection, for a fixed system without fixed columns under `shapeOkWith qlog`. -/
def SingleAllValidSysMultiWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : SAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true →
    let hdr : ShardHeader F D :=
      ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
    PreOk sys B a.preamble ∧
      (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M sys hdr.active hdr.logDegrees a.proof
          (zetaOfSingleTensorMulti s₀ M sys f a) W) ∧
      ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M sys hdr.active hdr.logDegrees a.proof
          (zetaOfSingleTensorMulti s₀ M sys f a) W →
        OneShardFieldWitness M sys T a.preamble (oneShardTuple sys hdr (projShard12 M sys W)) ∧
          ∀ U : ShardTuple sys hdr.active w01 K,
            InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
              hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval (M.ext.toModel (zetaOfSingleTensorMulti s₀ M sys f a)) =
              (projShard01 sys (projShard12 M sys W) i j).eval
                (M.ext.toModel (zetaOfSingleTensorMulti s₀ M sys f a))) →
            U = projShard01 sys (projShard12 M sys W)

/-- Good log for single-proof extraction with a fixed system without fixed columns. -/
def GoodValidSingleKWith (qlog : Circuit F → ℕ) (T : FixedTrace F)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : SAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    SingleAllValidSysMultiWith (qlog := qlog) s₀ M sys θ B T l a

/-- **Ideal knowledge soundness of the variable-arity single-proof verifier for a fixed system
without fixed columns** under `shapeOkWith qlog`. -/
theorem knowledge_singleTensorSysMulti_all_sqWith {qlog : Circuit F → ℕ} [Fintype K] [Fintype D]
    [Nonempty D] (T : FixedTrace F) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f (attempt out.1) = true) ∧
          CoveredPruned B (attempt out.1) ∧
          ¬ GoodValidSingleKWith (qlog := qlog) s₀ M sys θ B T l (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorMultiJ1O M sys hcap (singleVariant sys B) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
          hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt)
      (queryBoundOn_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B IsSqueezeQ hadvS
        attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set pa := attempt a
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  have hshape : Stark.shapeOkWith qlog sys pa.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAcceptsWith, verifyTensorMultiArityPrunedAcceptsWith,
      Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at hacc
    exact hacc.1.1
  have hhdr := headerOk_of_shapeOkSWith (qlog := qlog) sys B hshape hcov.claims hcov.claim_len
  have hpre : PreOk sys B pa.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  obtain ⟨hex1, hok, hsep⟩ := verifyTensorMultiArityPrunedSpongeJ1O_goodWith (qlog := qlog)
    s₀ M sys hcap θ B hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards hN
    hcast hlb hθρ hgood hf pa hcomp hacc hcov
  refine ⟨hpre, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys (M.baseRows (spongeCommittedRow l)) pa.proof.active
      pa.proof.logDegrees pa.proof.stage1Commit default default θ w01
      (projShard01 sys (projShard12 M sys W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys)
    (hdr := ⟨pa.proof.active, pa.proof.stage1Commit, pa.proof.logDegrees, pa.claims⟩) rfl
    (fun i j => hWball.1 i _)
    (fun i hfix j hj => by
      have hnone : sys.preprocessedIndices.getD (activeIndices pa.proof.active)[i] none = none := by
        rw [Array.getD_eq_getD_getElem?]
        rcases hg : sys.preprocessedIndices[(activeIndices pa.proof.active)[i]]? with _ | slot
        · rfl
        · obtain ⟨hk, hval⟩ := Array.getElem?_eq_some_iff.mp hg
          have h := Array.all_eq_true.mp hnf _ hk
          rw [hval] at h
          exact Option.isNone_iff_eq_none.mp h
      have hw0 : (sys.circuits.getD (activeIndices pa.proof.active)[i] default).preprocessedWidth = 0 :=
        hfixed _ (by rw [hnone]; rfl)
      dsimp only at hj
      omega)
    hcons hbal

end MultiWith

end Cryptix.CertiFRI.Exec.Stark
