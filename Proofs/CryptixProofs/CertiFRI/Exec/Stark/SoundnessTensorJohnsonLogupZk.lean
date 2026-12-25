import CryptixProofs.CertiFRI.Exec.Stark.StateTensorJohnsonLogupZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZk
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonMaskedLinkZk

/-!
# One-shard ideal-model soundness of the hiding verifier with LogUp balance

Hiding counterpart of `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1`
(`Exec/Stark/SoundnessTensorJohnsonLogup.lean`): the multi-arity hiding batch verifier
`Stark.verifyBatchTensorMultiArityZk` with salted pruned openings against an incremental sponge,
one shard (`B.shards = 1`), constraints and lookup balance.

The state function is `sdoomedTensorMultiJ1LZk` on the chain with unsalted readings
(`sdoomedTensorMultiJ1LZkU`); the chain of a shard is that of `Exec/Stark/SoundnessBatchZk.lean`
(`verifyBatchTensorMultiArityPrunedSpongeJZk_good`), which gives the absence of the shard failure
and the logical transcript of the shard (`ShardTranscript`), from which the lookup clauses of the
state function are read.

The conclusion is a tuple of the shard-wide hiding ball satisfying the constraints of the hiding
check (a predicate `Ok` on tuples, chosen with the shard events) whose lookup messages are
balanced. The residual identity of such a tuple is the property `JEventsZk.ResidualOn` of the
events; `residualOn_plainZk` is the instance of the events of `System.hidingView`
(`toModel_residual_of_shardTupleZk`), `residualOn_maskedZk` that of the events of the masked
check (`toModel_residual_of_shardTupleZkMasked`). The events of the hiding check,
`JEventsZk.hidingZk`, are the masked ones on shards with more than one active circuit and those
of `System.hidingView` on the others, so the final theorem holds for any number of active
circuits.

## Main definitions

* `sdoomedTensorMultiJ1LZkU`, `viewOfProofZk`, `JEventsZk.ResidualOn`, `tupleOkPlainZk`,
  `tupleOkIte`, `SingleShardSoundJZk`, `BatchViolatesOrUnbalancedJ1Zk`.
* `JEventsZk.maskedZk`, `JEventsZk.hidingZk`, `tupleOkMaskedZk`, `tupleOkZk`,
  `BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk`.

## Main results

* `prob_not_goodLogTensorMultiSpongeJ1ZkU_le`, `goodOfDoomedZk_sdoomedTensorMultiJ1LZk`,
  `failCongrZk_of_goodOn`, `residualOn_plainZk`, `JEventsZk.ResidualOn.ite`.
* `verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events`: for any good events with
  the residual property.
* `JEventsZk.goodOn_maskedZk`, `JEventsZk.goodOn_hidingZk`, `residualOn_maskedZk`,
  `residualOn_hidingZk`.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk`: **the probability that the hiding
  batch verifier accepts a covered one-shard batch whose shard has no tuple of its hiding ball
  satisfying the constraints of the hiding check with balanced lookup messages is at most
  `N * εmax + 3 N ^ 2 / (2 |D|)`**, any number of active circuits.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## 1. The state function on unsalted readings -/

section StateU

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (sw : ℕ)

/-- **The one-shard hiding state function on a chain read through the sponge**:
`sdoomedTensorMultiJ1LZk` on the chain with unsalted readings. -/
def sdoomedTensorMultiJ1LZkU (V : Variant F EF D) (θ : ℝ) (B : Bounds) (E : JEventsZk F EF D K)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E (unsaltMsgs sw msgs) chals

omit [DecidableEq F] [DecidableEq EF] in
/-- The empty transcript is in the state. -/
theorem sdoomedTensorMultiJ1LZkU_nil (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (E : JEventsZk F EF D K) :
    sdoomedTensorMultiJ1LZkU (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap sw V θ B E [] [] :=
  sdoomedTensorMultiJ1LZk_nil

/-- **The probability of a bad log for the one-shard hiding state function on unsalted
readings**: at most `N * εmax + 3 N ^ 2 / (2 |D|)`, with the round errors `roundErrJ1Zk`. -/
theorem prob_not_goodLogTensorMultiSpongeJ1ZkU_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (E : JEventsZk F EF D K) (r : ℕ)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJ1LZkU M sys prm hcap sw V θ B E) s₀ r l)
      c [] ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m => by
      have h := (fractionLE_sdoomedTensorMultiJ1LZk hheightOk htwo hE hεpcs hθ0 hθ1 hgap hL
        hfslots hslots hcommit hquery hwidth hpcs (msgs := unsaltMsgs sw msgs)
        (by rw [length_unsaltMsgs]; exact hlen) (m.1, unsaltCom sw m.2) hd).mono_right
        (hε (unsaltMsgs sw msgs).length)
      unfold sdoomedTensorMultiJ1LZkU
      simpa only [unsaltMsgs_append] using h)
    hc

variable {M sys prm hcap}

omit [DecidableEq F] [DecidableEq EF] in
/-- **The one-shard hiding state function rules out the constraint failure `E.CF`** (the plug
point `GoodOfDoomedZk`), for good shard events. -/
theorem goodOfDoomedZk_sdoomedTensorMultiJ1LZk [Fintype K] {V : Variant F EF D} {B : Bounds}
    {θ : ℝ} {E : JEventsZk F EF D K} {L zb : ℕ}
    (hE : E.GoodOn M sys prm (fun _ => True) θ L zb) :
    GoodOfDoomedZk (fslots := fslots) (slots := slots) (width := width) M sys prm hcap V B
      (sdoomedTensorMultiJ1LZk M sys prm hcap V θ B E) E.CF :=
  fun _ _ hd _ hdec hpre _ hhdr hs hlen hcheck hpow hacc =>
    (good_and_bal_of_sdoomedTensorMultiJ1LZk hE hd hdec hpre hhdr hs hlen hcheck hpow hacc).1

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The constraint failure of good shard events reads the committed rows only at the
commitments of the shard. -/
theorem failCongrZk_of_goodOn [Fintype K] {θ : ℝ} {E : JEventsZk F EF D K} {L zb : ℕ}
    (hE : E.GoodOn M sys prm (fun _ => True) θ L zb) : FailCongrZk sys E.CF :=
  fun v _ _ h1 h2 _ h3 => hE.congrC v v _ _ trivial rfl rfl rfl rfl rfl rfl h1 h2 h3

end StateU

/-! ## 2. Tuples satisfying the constraints, and the residual -/

section ResidualZk

/-- The view of a hiding shard at its header, its proof and its lookup challenges, with `α` and
`ζ` set to `0` (the constraint failure does not read them). -/
def viewOfProofZk {IP CP : Type} (M : StarkModel F EF K) (hdr : ShardHeader F D)
    (proof : Proof F EF D IP CP) (β γ : EF) : ShardView F EF D K :=
  ⟨hdr, proof.stage2Commit, proof.quotientCommit, (claimsAccumulator β γ hdr.claims).2,
    proof.intermediateAccumulators, M.ext.toModel β, M.ext.toModel γ, 0, 0⟩

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **The residual property of shard events** for a predicate `Ok` on the shard tuples, on the
headers satisfying `G`: for a proof passing `shapeOkZk` with an agreeing header whose claims pass
their accumulator check, the absence of the constraint failure gives a tuple of the shard-wide
hiding ball satisfying `Ok` whose `pre ++ main` lookup messages sum to the residual of the proof
when no denominator vanishes. -/
def JEventsZk.ResidualOn (E : JEventsZk F EF D K)
    (Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop)
    (G : ShardHeader F D → Prop) (θ : ℝ) : Prop :=
  ∀ (hdr : ShardHeader F D) {IP CP : Type} (proof : Proof F EF D IP CP) (β γ : EF)
    (com : Compiled.Committed K D), G hdr → shapeOkZk prm sys proof = true →
    hdr.active = proof.active → hdr.stage1Commit = proof.stage1Commit →
    hdr.logDegrees = proof.logDegrees → (claimsAccumulator β γ hdr.claims).1 = true →
    ¬ E.CF (viewOfProofZk M hdr proof β γ) com →
    ∃ V : ShardTuple sys hdr.active w12 K,
      InShardBallZk M sys prm com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
        proof.quotientCommit θ w12 V ∧
      Ok (viewOfProofZk M hdr proof β γ) com V ∧
      ((∀ it ∈ headerTupleItems M sys hdr (projShard01 sys V),
          M.ext.toModel β + (fpPoly it.2).eval (M.ext.toModel γ) ≠ 0) →
        M.ext.toModel (Stark.residual proof) =
          lookupSum (M.ext.toModel β) (M.ext.toModel γ)
            (headerTupleItems M sys hdr (projShard01 sys V)))

/-- **A shard tuple satisfies the constraints of the check of `System.hidingView`**: no active
circuit fails a row constraint (by `circCFail_hidingView_iff`, the row constraints of the
system). -/
def tupleOkPlainZk (v : ShardView F EF D K) (_com : Compiled.Committed K D)
    (V : ShardTuple sys v.hdr.active w12 K) : Prop :=
  ∀ i : Fin (activeIndices v.hdr.active).length,
    ¬ CircCFail M sys.hidingView v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0)
      (v.accs.map M.ext.toModel) ((activeIndices v.hdr.active)[i], i.val)
      (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView
        (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView) (V i))

/-- The predicate `Ok₁` on shards with more than one active circuit, `Ok₂` on the others. -/
def tupleOkIte
    (Ok₁ Ok₂ : (v : ShardView F EF D K) → Compiled.Committed K D →
      ShardTuple sys v.hdr.active w12 K → Prop)
    (v : ShardView F EF D K) (com : Compiled.Committed K D)
    (V : ShardTuple sys v.hdr.active w12 K) : Prop :=
  if usesAccMask (activeIndices v.hdr.active).length then Ok₁ v com V else Ok₂ v com V

variable {M sys prm}

omit [DecidableEq F] [DecidableEq EF] in
/-- **The residual property of the events of `System.hidingView`**, with `tupleOkPlainZk`
(`toModel_residual_of_shardTupleZk`). -/
theorem residualOn_plainZk (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) (G : ShardHeader F D → Prop)
    (θ : ℝ) :
    (JEventsZk.plainZk M sys prm θ).ResidualOn M sys prm (tupleOkPlainZk M sys) G θ := by
  rintro ⟨act, st1, logs, claims⟩ IP CP proof β γ com _ hshape hact hst1 hlog hclaims hCF
  dsimp only at hact hst1 hlog hclaims
  subst hact hst1 hlog
  have hCF' : ¬ ShardCFailJZk M sys prm θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := hCF
  unfold ShardCFailJZk at hCF'
  push Not at hCF'
  obtain ⟨V, hV, hok⟩ := hCF'
  refine ⟨V, hV, hok, fun hne => ?_⟩
  exact toModel_residual_of_shardTupleZk (prm := prm)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩) hplain h2 hshape rfl rfl
    htwo hclaims V hok hne

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The residual property on fewer headers. -/
theorem JEventsZk.ResidualOn.mono_hdr {E : JEventsZk F EF D K}
    {Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop} {G G' : ShardHeader F D → Prop} {θ : ℝ} (h : E.ResidualOn M sys prm Ok G θ)
    (hG : ∀ h, G' h → G h) : E.ResidualOn M sys prm Ok G' θ :=
  fun hdr _ _ proof β γ com hg => h hdr proof β γ com (hG _ hg)

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Choosing the events and the predicate by the number of active circuits**: the residual
property of `JEventsZk.ite E₁ E₂` with `tupleOkIte Ok₁ Ok₂` on the headers satisfying `G`, from
that of `E₁, Ok₁` on those of them with more than one active circuit and of `E₂, Ok₂` on the
others. -/
theorem JEventsZk.ResidualOn.ite {E₁ E₂ : JEventsZk F EF D K}
    {Ok₁ Ok₂ : (v : ShardView F EF D K) → Compiled.Committed K D →
      ShardTuple sys v.hdr.active w12 K → Prop} {G : ShardHeader F D → Prop} {θ : ℝ}
    (h₁ : E₁.ResidualOn M sys prm Ok₁
      (fun h => G h ∧ usesAccMask (activeIndices h.active).length = true) θ)
    (h₂ : E₂.ResidualOn M sys prm Ok₂
      (fun h => G h ∧ usesAccMask (activeIndices h.active).length = false) θ) :
    (JEventsZk.ite E₁ E₂).ResidualOn M sys prm (tupleOkIte sys Ok₁ Ok₂) G θ := by
  intro hdr IP CP proof β γ com hg hshape hact hst1 hlog hclaims hCF
  rcases Bool.eq_false_or_eq_true (usesAccMask (activeIndices hdr.active).length) with hu | hu
  · have hCF' : ¬ E₁.CF (viewOfProofZk M hdr proof β γ) com := by
      simpa only [JEventsZk.ite, viewOfProofZk, hu, ↓reduceIte] using hCF
    obtain ⟨V, hV, hok, hres⟩ :=
      h₁ hdr proof β γ com ⟨hg, hu⟩ hshape hact hst1 hlog hclaims hCF'
    refine ⟨V, hV, ?_, hres⟩
    simpa only [tupleOkIte, viewOfProofZk, hu, ↓reduceIte] using hok
  · have hCF' : ¬ E₂.CF (viewOfProofZk M hdr proof β γ) com := by
      simpa only [JEventsZk.ite, viewOfProofZk, hu, Bool.false_eq_true, ↓reduceIte] using hCF
    obtain ⟨V, hV, hok, hres⟩ :=
      h₂ hdr proof β γ com ⟨hg, hu⟩ hshape hact hst1 hlog hclaims hCF'
    refine ⟨V, hV, ?_, hres⟩
    simpa only [tupleOkIte, viewOfProofZk, hu, Bool.false_eq_true, ↓reduceIte] using hok

end ResidualZk

/-! ## 3. One-shard soundness with lookup balance -/

section BatchJ1Zk

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **A one-shard witness of a hiding proof**: one tuple of the shard-wide hiding ball satisfying
`Ok` (the constraints of the hiding check) whose lookup messages, with those of the preamble, are
balanced. -/
def SingleShardSoundJZk
    (Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop)
    (com : Compiled.Committed K D) (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    {IP CP : Type} (proof : Proof F EF D IP CP) (β γ : EF) : Prop :=
  ∃ V : ShardTuple sys hdr.active w12 K,
    InShardBallZk M sys prm com hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
      proof.quotientCommit θ w12 V ∧
    Ok (viewOfProofZk M hdr proof β γ) com V ∧
    Balanced (allTupleItems M sys pre hdr (projShard01 sys V))

/-- **The hiding batch violates its constraints or its lookups are unbalanced**: its first shard,
with a header satisfying `G`, has no tuple of its hiding ball, read through
`unsaltCom sw (spongeCommittedRow l)` at the lookup challenges of the batch, satisfying `Ok` with
balanced lookup messages. -/
def BatchViolatesOrUnbalancedJ1Zk (sw : ℕ)
    (Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop)
    (G : ShardHeader F D → Prop) (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) :
    Prop :=
  ∃ (hdr : ShardHeader F D)
    (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))),
    a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧ G hdr ∧
    ¬ SingleShardSoundJZk M sys prm θ Ok (M.baseRows (unsaltCom sw (spongeCommittedRow l)))
        a.preamble hdr proof (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
        (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem array_eq_singleton_of_size_oneZk {α : Type} {arr : Array α} {x : α}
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
/-- Acceptance of the hiding batch verifier gives its lookup-sum checks. -/
private theorem sums_of_batchAcceptsZk {f : ∀ x, STAns F EF D K fslots slots width x}
    {a : BAttemptPrunedZk F EF D S}
    (hacc : batchTensorMultiArityPrunedAcceptsZk M sys prm ι f a = true) :
    (messagesAccumulator (batchLookupZk M sys f a.preamble).1 (batchLookupZk M sys f a.preamble).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true ∧
      (∀ (i : ℕ) (hdr : ShardHeader F D)
        (proof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
          (HidingMultiProof S (PrunedPaths D))),
        a.preamble.headers[i]? = some hdr → a.proofs[i]? = some proof →
        (claimsAccumulator (batchLookupZk M sys f a.preamble).1
          (batchLookupZk M sys f a.preamble).2 hdr.claims).1 = true) ∧
      (a.proofs.foldl (fun total proof => total + Stark.residual proof)
        (messagesAccumulator (batchLookupZk M sys f a.preamble).1
          (batchLookupZk M sys f a.preamble).2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true := by
  simp only [batchTensorMultiArityPrunedAcceptsZk, Stark.verifyBatchTensorMultiArityZk,
    Bool.and_eq_true, List.all_eq_true] at hacc
  obtain ⟨-, ⟨hmsgs, hall⟩, hzero⟩ := hacc
  refine ⟨hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensorMultiArityZk, Bool.and_eq_true] at h
  exact h.2.1

/-- **Deterministic one-shard soundness of the hiding batch verifier with lookup balance in a
good log.** For good shard events `E` with the residual property for `Ok` on the headers
satisfying `G`: an accepted covered one-shard hiding batch, whose verification run ends in a
good log of the state function on unsalted readings, does not violate its constraints or its
lookup balance, given the unpruning of accepted hiding checks against the oracle. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good [Fintype K]
    (hheightOk : sys.HeightOk) (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    {E : JEventsZk F EF D K} {L zb : ℕ} (hE : E.GoodOn M sys prm (fun _ => True) θ L zb)
    {Ok : (v : ShardView F EF D K) → Compiled.Committed K D → ShardTuple sys v.hdr.active w12 K →
      Prop} {G : ShardHeader F D → Prop} (hR : E.ResidualOn M sys prm Ok G θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1LZkU M sys prm hcap sw (batchVariant sys B N) θ B E)
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (hunp : UnpruneZk s₀ M sys prm ι hcap f)
    (a : BAttemptPrunedZk F EF D S) {l₀ : Log (STAnsSponge F EF D K fslots slots width)}
    {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f a = true)
    (hcov : BatchCoveredZk B a) :
    ¬ BatchViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw Ok G l f a := by
  rintro ⟨hdr, proof, hhdr, hproof, hG, hviol⟩
  set β := (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).1
  set γ := (batchLookupZk M sys (spongeToFS s₀ f) a.preamble).2
  set com := M.baseRows (unsaltCom sw (spongeCommittedRow l))
  obtain ⟨⟨α, ζ, hno⟩, -, hT⟩ := verifyBatchTensorMultiArityPrunedSpongeJZk_good s₀ M sys prm ι
    hcap B hN hcast (goodOfDoomedZk_sdoomedTensorMultiJ1LZk hE) (failCongrZk_of_goodOn hE)
    hheightOk (P := sdoomedTensorMultiJ1LZkU M sys prm hcap sw (batchVariant sys B N) θ B E)
    (fun _ _ h => h) (sdoomedTensorMultiJ1LZkU_nil M sys prm hcap sw _ θ B E) hgood hf hunp a hout
    hacc hcov hhdr hproof
  obtain ⟨hsz, hall⟩ :=
    shardOkTensorMultiArityZk_of_batchAcceptsZk M sys prm ι (f := spongeToFS s₀ f) hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall 0 hdr proof hhdr hproof
  obtain ⟨hmsgs, hclaims, hzero⟩ := sums_of_batchAcceptsZk M sys prm ι (f := spongeToFS s₀ f) hacc
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shapeOkZk sys prm B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hhdr1 : a.preamble.headers = #[hdr] :=
    array_eq_singleton_of_size_oneZk (by
      have := hcov.shards
      have := (Array.getElem?_eq_some_iff.mp hhdr).1
      omega) hhdr
  have hproof1 : a.proofs = #[proof] :=
    array_eq_singleton_of_size_oneZk (by
      have := hcov.shards
      have := (Array.getElem?_eq_some_iff.mp hhdr).1
      omega) hproof
  -- The lookup clauses of the logical transcript of the shard.
  obtain ⟨msgs, chals, hP, hlen2, hraw0, hcom0, hβc, hγc⟩ := hT
  have hdecU : (batchVariant (EF := EF) sys B N).dec0 (rawAt (unsaltMsgs sw msgs) 0) =
      some a.preamble := by
    rw [rawAt_unsaltMsgs, hraw0]; exact hdec
  have hbal := ((hP a.preamble hdecU hpre).1 hdr hhdr1).2 (by rw [length_unsaltMsgs]; exact hlen2)
  rw [hβc, hγc] at hbal
  have hc1 : com hdr.stage1Commit = M.baseRows (comAt (unsaltMsgs sw msgs) 0) hdr.stage1Commit := by
    refine baseRows_congrZk M ?_
    rw [comAt_unsaltMsgs, hcom0]
    refine unsaltCom_congr (ite_eq_left ?_).symm
    rw [hdigs]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩)
  have hc3 : ∀ root, sys.preprocessedCommit = some root →
      com root = M.baseRows (comAt (unsaltMsgs sw msgs) 0) root := by
    intro root hroot
    refine baseRows_congrZk M ?_
    rw [comAt_unsaltMsgs, hcom0]
    refine unsaltCom_congr (ite_eq_left ?_).symm
    rw [hdigs, hroot]
    exact List.mem_append_left _ List.mem_cons_self
  -- No constraint failure, hence a tuple of the ball satisfying `Ok`.
  have hCF : ¬ E.CF (viewOfProofZk M hdr proof β γ) com := fun h =>
    hno ((hE.congrC (viewOfProofZk M hdr proof β γ)
      ⟨hdr, proof.stage2Commit, proof.quotientCommit, _, _, _, _, α, ζ⟩
      com com trivial rfl rfl rfl rfl rfl rfl rfl
      rfl fun _ _ => rfl).mp h)
  obtain ⟨V, hV, hok, hres⟩ := hR hdr proof β γ com hG hshape hactive hstage1 hlogs
    (hclaims 0 hdr proof hhdr hproof) hCF
  refine hviol ⟨V, hV, hok, ?_⟩
  by_contra hnb
  have hU : InShardBallZk M sys prm (M.baseRows (comAt (unsaltMsgs sw msgs) 0)) hdr.active
      hdr.logDegrees hdr.stage1Commit default default θ w01 (projShard01 sys V) :=
    (inShardBallZk01_congr hc1 hc3).mp
      (inShardBallZk_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hV)
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal (projShard01 sys V) hU hnb)
  have hres' := hres fun it hit => hne it (by
    rw [allTupleItems]
    exact List.mem_append_left _ hit)
  have hm : M.ext.toModel (messagesAccumulator β γ
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (a.preamble.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hsumZero : M.ext.toModel (messagesAccumulator β γ
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0 := by
    rw [hproof1] at hzero
    have hz : ((messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        Stark.residual proof == 0) = true := hzero
    rw [← M.ext.map_add]
    exact ((M.ext.beq_iff _ _).mp hz).trans M.ext.map_zero
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres', ← hm, add_comm]
  exact hsumZero

/-- **One-shard ideal-model soundness of the hiding batch verifier with lookup balance**, beyond
the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`), under any bound `εpcs` on the round errors of
the joint opening protocol at the hiding shapes: for shard events good on every header, with the
residual property for `Ok` on the headers satisfying `G`, an adversary making `Q` oracle queries
produces, with probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`
(`N = Q + B.shards * shardQueriesPrunedSponge sys B twoAdicity`), a covered one-shard hiding
batch that the verifier accepts and whose shard, with a header satisfying `G`, has no tuple of its
hiding ball satisfying `Ok` with balanced lookup messages. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events [Fintype K] [Fintype D]
    [Nonempty D] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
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
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw Ok G l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ1ZkU_le M sys prm hcap sw s₀ (batchVariant sys B N) θ B E
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hE hεpcs hθ0 hθ1
      hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B hadv
        attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys prm ι hcap θ B hheightOk
    hshards1 hN hcast hE hR hgood hf (hunp f) (attempt a) hcomp hacc hcov hviol

end BatchJ1Zk

/-! ## 4. The events of the hiding check for any number of active circuits -/

section HidingEventsZk

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)

/-- **The shard events of the masked check** (more than one active circuit): `ShardCFailJZkMasked`,
`ShardAFailJZkMasked`, `ShardZFailJZkMasked` at the commitments, the challenges and the
accumulators of the view. -/
def JEventsZk.maskedZk (θ : ℝ) : JEventsZk F EF D K where
  CF v com := ShardCFailJZkMasked M sys prm θ com v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
  AF v com := ShardAFailJZkMasked M sys prm θ com v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
    v.α
  ZF v com := ShardZFailJZkMasked M sys prm θ com v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
    v.α v.ζ

/-- **The shard events of the hiding check**: those of the masked check on shards with more than
one active circuit, those of `System.hidingView` on the others. -/
def JEventsZk.hidingZk (θ : ℝ) : JEventsZk F EF D K :=
  JEventsZk.ite (JEventsZk.maskedZk M sys prm θ) (JEventsZk.plainZk M sys prm θ)

/-- **A shard tuple satisfies the masked constraints**: some mask tuple forms with it a pair of the
shard-wide hiding ball with the mask, and no active circuit fails a masked row constraint with its
columns and that mask. -/
def tupleOkMaskedZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D)
    (V : ShardTuple sys v.hdr.active w12 K) : Prop :=
  ∃ u : Fin (maskWidthZk M v.hdr.active) → K[X],
    InShardBallZkMasked M sys prm com v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
      v.quot θ w12 V u ∧
    ∀ i : Fin (activeIndices v.hdr.active).length,
      ¬ CircCFailMasked M sys.hidingView v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0)
        (v.accs.map M.ext.toModel) (activeIndices v.hdr.active).length (tupleAt u)
        ((activeIndices v.hdr.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView
          (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default).hidingView) (V i))

/-- **A shard tuple satisfies the constraints of the hiding check**: the masked constraints with
more than one active circuit, those of `System.hidingView` otherwise. -/
def tupleOkZk (θ : ℝ) (v : ShardView F EF D K) (com : Compiled.Committed K D)
    (V : ShardTuple sys v.hdr.active w12 K) : Prop :=
  tupleOkIte sys (tupleOkMaskedZk M sys prm θ) (tupleOkPlainZk M sys) v com V

variable {M sys prm}

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The events of the masked check are good on the headers with more than one active circuit**,
with the `ζ` bound `zetaBoundZkMasked`; the link is `claimsFailJoint_of_shardZFailJZkMasked`. -/
theorem JEventsZk.goodOn_maskedZk [Fintype K] (hfixed : sys.FixedOk) {θ : ℝ} {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) :
    (JEventsZk.maskedZk M sys prm θ).GoodOn M sys prm
      (fun h => usesAccMask (activeIndices h.active).length = true) θ L
      (zetaBoundZkMasked sys) where
  congrC v v' com com' _ hh h2 hb hg ha0 has h1 h2' h3 := by
    obtain ⟨hdr, s2, q, a0, as, b, g, α, ζ⟩ := v
    obtain ⟨hdr', s2', q', a0', as', b', g', α', ζ'⟩ := v'
    dsimp only at hh h2 hb hg ha0 has h1 h2' h3 ⊢
    subst hh h2 hb hg ha0 has
    exact shardCFailJZkMasked_congr h1 h2' h3
  congrA v v' com com' _ hh h2 hb hg ha0 has hα h1 h2' h3 := by
    obtain ⟨hdr, s2, q, a0, as, b, g, α, ζ⟩ := v
    obtain ⟨hdr', s2', q', a0', as', b', g', α', ζ'⟩ := v'
    dsimp only at hh h2 hb hg ha0 has hα h1 h2' h3 ⊢
    subst hh h2 hb hg ha0 has hα
    exact shardAFailJZkMasked_congr h1 h2' h3
  alpha B v com _ hh htwo hCF :=
    fractionLE_shardAlphaFailJZkMasked hθ0 hθ1 hgap hL htwo hh.active.le hCF
  zeta B v com _ hh htwo hAF :=
    fractionLE_shardZetaFailJZkMasked hθ0 hθ1 hgap hL htwo hh.active.le hh.logDegree_le
      hh.logDegrees hAF
  link v hs values com hu hcheck hZF hoff := by
    obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hvals, hcons, hzeta⟩ := hcheck
    have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
    have heq : hidingShape sys M.extData.d prm proof.active proof.logDegrees =
        v.shapeZk M sys prm := by
      unfold ShardView.shapeZk; rw [hact, hlog]
    have hzeta' : zetaOk proof (rep M v.ζ) = true := by
      simp only [zetaOkZk, Bool.and_eq_true] at hzeta
      exact hzeta.1
    have hZF' : ShardZFailJZkMasked M sys prm θ com proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel (rep M v.β))
        (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
    have hoff' : OffCosetsZk M sys prm proof.active proof.logDegrees
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hrep]; exact hoff
    have key : ∀ (shape : ClaimShape)
        (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
        shape = v.shapeZk M sys prm →
        ClaimsFailJoint
          (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
          (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
          ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
            (view M.toFieldModel sys.fri shape
              (firstMessage (v.commitments sys) (shapePointsZk (F := F) shape (rep M v.ζ))
                values))
            com) →
        ClaimsFailJoint
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).ldt
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).shift θ
          ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (M.wellFormed sys.fri _ hs.two)).claims
            (view M.toFieldModel sys.fri (v.shapeZk M sys prm)
              (firstMessage (v.commitments sys)
                (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) values))
            com) := by
      intro shape htwo h; subst h; exact id
    have hcf := claimsFailJoint_of_shardZFailJZkMasked (com := com) hfixed proof hshape
      (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) (by rw [hact]; exact hu) hcons
      hzeta' (by rw [heq]; exact hs.two) (by rw [heq]; exact hs.final) hθρ hoff' hZF'
    have hcom : (openingClaimsZk sys proof (rep M v.ζ)).map (·.commitment) =
        v.commitments sys := by
      unfold openingClaimsZk ShardView.commitments
      rw [hst1, hst2, hq]
      cases sys.preprocessedCommit <;> simp
    rw [hcom, claimPoints_openingClaimsZk prm sys proof hshape, ← M.degree_eq, hvals] at hcf
    exact key _ (by rw [heq]; exact hs.two) heq hcf

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The events of the hiding check are good on every header**, with the `ζ` bound
`zetaBoundZkMasked`. -/
theorem JEventsZk.goodOn_hidingZk [Fintype K] (hfixed : sys.FixedOk) {θ : ℝ} {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) :
    (JEventsZk.hidingZk M sys prm θ).GoodOn M sys prm (fun _ => True) θ L
      (zetaBoundZkMasked sys) :=
  JEventsZk.GoodOn.ite (JEventsZk.goodOn_maskedZk hfixed hθ0 hθ1 hgap hL hθρ)
    ((JEventsZk.goodOn_plainZk hfixed hθ0 hθ1 hgap hL hθρ).mono_zb
      (zetaBoundZk_le_zetaBoundZkMasked sys))

omit [DecidableEq F] [DecidableEq EF] in
/-- **The residual property of the events of the masked check**, with `tupleOkMaskedZk`
(`toModel_residual_of_shardTupleZkMasked`: the masks telescope). -/
theorem residualOn_maskedZk (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) (G : ShardHeader F D → Prop)
    (θ : ℝ) :
    (JEventsZk.maskedZk M sys prm θ).ResidualOn M sys prm (tupleOkMaskedZk M sys prm θ) G θ := by
  rintro ⟨act, st1, logs, claims⟩ IP CP proof β γ com _ hshape hact hst1 hlog hclaims hCF
  dsimp only at hact hst1 hlog hclaims
  subst hact hst1 hlog
  have hCF' : ¬ ShardCFailJZkMasked M sys prm θ com proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
      (M.ext.toModel γ) (M.ext.toModel (claimsAccumulator β γ claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := hCF
  unfold ShardCFailJZkMasked at hCF'
  push Not at hCF'
  obtain ⟨V, u, hV, hok⟩ := hCF'
  refine ⟨V, inShardBallZk_of_masked hV, ⟨u, hV, hok⟩, fun hne => ?_⟩
  exact toModel_residual_of_shardTupleZkMasked (prm := prm)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩) hplain h2 hshape rfl rfl
    htwo hclaims V u hok hne

omit [DecidableEq F] [DecidableEq EF] in
/-- **The residual property of the events of the hiding check**, with `tupleOkZk`, on every
header. -/
theorem residualOn_hidingZk (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) (θ : ℝ) :
    (JEventsZk.hidingZk M sys prm θ).ResidualOn M sys prm (tupleOkZk M sys prm θ)
      (fun _ => True) θ :=
  JEventsZk.ResidualOn.ite (residualOn_maskedZk hplain h2 htwo _ θ)
    (residualOn_plainZk hplain h2 htwo _ θ)

end HidingEventsZk

/-! ## 5. One-shard soundness of the hiding verifier with lookup balance -/

section HidingJ1Zk

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Bounds)

/-- **The one-shard hiding batch violates its constraints or its lookups are unbalanced**: its
shard has no tuple of its hiding ball, read through `unsaltCom sw (spongeCommittedRow l)` at the
lookup challenges of the batch, satisfying the constraints of the hiding check (`tupleOkZk`: the
masked check with more than one active circuit) with balanced lookup messages. -/
def BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk (sw : ℕ)
    (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPrunedZk F EF D S) :
    Prop :=
  BatchViolatesOrUnbalancedJ1Zk s₀ M sys prm θ sw (tupleOkZk M sys prm θ) (fun _ => True) l f a

/-- **One-shard (`B.shards = 1`) ideal-model soundness of the hiding batch verifier with LogUp
balance**, any number of circuits and of active circuits, beyond the unique-decoding radius
(`2 ^ (-lb) < θ ^ 2`), under any bound `εpcs` on the round errors of the joint opening protocol
at the hiding shapes and given the unpruning of accepted hiding checks (`UnpruneZk`): an adversary
making `Q` oracle queries produces, with probability at most `N * εmax + 3 N ^ 2 / (2 |D|)`
(`N = Q + B.shards * shardQueriesPrunedSponge sys B twoAdicity`), a covered one-shard hiding batch
that the verifier accepts and whose shard has no tuple of its hiding ball satisfying the
constraints of the hiding check with balanced lookup messages. The round errors are
`roundErrJ1Zk` with the `ζ` bound `zetaBoundZkMasked`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk [Fintype K] [Fintype D]
    [Nonempty D] (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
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
    (hunp : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀ M sys prm θ sw l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSpongeZk s₀ M sys prm ι hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_of_events s₀ M sys prm ι hcap θ B
    hheightOk htwo hshards1 hN hcast (JEventsZk.goodOn_hidingZk hfixed hθ0 hθ1 hgap hL hθρ)
    (residualOn_hidingZk hplain h2 (by omega) θ) hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit
    hquery hwidth hpcs hε h0 hunp hadv attempt

end HidingJ1Zk

end Cryptix.CertiFRI.Exec.Stark
