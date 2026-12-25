import CryptixProofs.CertiFRI.Exec.Stark.StateTensorJohnsonLogup
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# Single-Shard (`S = 1`) Johnson-Regime STARK Soundness + LogUp Balance (Sponge ROM)

Closes the Johnson-regime LogUp balance gap for single-shard (`S = 1`, `B.shards = 1`) tensor
STARKs — for arbitrary numbers of circuits and heights, in BOTH binary (`v6`) and multi-arity
(`EP1`) FRI modes, using Plonky3's `prunedMmcs` and incremental sponge chaining (`c = 3 / 2`):

* `SingleShardSoundJ`: ONE shard-wide polynomial tuple `V : ShardTuple sys hdr.active w12 K` in
  the pullback Johnson ball (`InShardBall ... θ w12 V`) that SIMULTANEOUSLY:
  1. satisfies every AIR & LogUp-recurrence constraint of every active circuit (`∀ i, ¬ CircCFail`),
  2. has globally balanced LogUp lookup items (`Balanced (allTupleItems M sys pre hdr (projShard01 sys V))`).
* `soundness_verifyTensorPrunedSpongeJ1`: pruned single-proof binary tensor STARK soundness +
  LogUp balance in the Johnson regime (`c = 3 / 2` sponge ROM).
* `soundness_verifyBatchTensorPrunedSpongeJ1`: pruned single-shard batch (`B.shards = 1`) binary
  tensor STARK soundness + LogUp balance in the Johnson regime (`c = 3 / 2` sponge ROM).
* `soundness_verifyTensorMultiArityPrunedSpongeJ1`: pruned single-proof multi-arity tensor STARK
  soundness + LogUp balance in the Johnson regime (`c = 3 / 2` sponge ROM).
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJ1`: pruned single-shard batch (`B.shards = 1`)
  multi-arity tensor STARK soundness + LogUp balance in the Johnson regime (`c = 3 / 2` sponge ROM).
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

/-! ## 1. Joint single-shard witness predicate & array helpers -/

section WitnessPred

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Joint single-shard Johnson witness**: ONE shard-wide `w12` tuple `V` in the pullback Johnson
ball (`InShardBall ... θ w12 V`, sharing a single common `θ`-dense subset `A ⊆ M.subgroup H`
across all active circuits and heights) simultaneously satisfying ALL constraints of every active
circuit AND global LogUp balance (`Balanced (allTupleItems ... (projShard01 sys V))`). -/
def SingleShardSoundJ (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (com : Compiled.Committed K D) (pre : BatchPreamble F D) (hdr : ShardHeader F D)
    (stage2 quot : D) (β γ acc0 : K) (accs : Array K) : Prop :=
  ∃ V : ShardTuple sys hdr.active w12 K,
    InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot θ w12 V ∧
    (∀ i : Fin (activeIndices hdr.active).length,
      ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs ((activeIndices hdr.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices hdr.active)[i] default)) (V i))) ∧
    Balanced (allTupleItems M sys pre hdr (projShard01 sys V))

/-- Violation predicate for single-proof pruned sponge STARK in the Johnson regime:
no shard-wide `w12` tuple in the pullback Johnson ball satisfies both all constraints and
global LogUp balance. -/
def ViolatesOrUnbalancedTensorPrunedSpongeJ1 (s₀ : D) (M : StarkModel F EF K) (sys : System F D)
    (θ : ℝ) (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) : Prop :=
  let lu := lookupOfTensorPruned M sys (spongeToFS s₀ f) a
  ¬ SingleShardSoundJ M sys θ (M.baseRows (spongeCommittedRow l))
      a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
      a.proof.stage2Commit a.proof.quotientCommit
      (M.ext.toModel lu.1) (M.ext.toModel lu.2)
      (M.ext.toModel (claimsAccumulator lu.1 lu.2 a.claims).2)
      (a.proof.intermediateAccumulators.map M.ext.toModel)

/-- Violation predicate for single-shard (`B.shards = 1`) batch pruned sponge STARK in the Johnson
regime: shard 0 fails to admit a single shard-wide `w12` tuple in the pullback Johnson ball
satisfying both all constraints and global LogUp balance. -/
def BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 (s₀ : D) (M : StarkModel F EF K)
    (sys : System F D) (θ : ℝ) (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Prop :=
  ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
    let lu := batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a
    ¬ SingleShardSoundJ M sys θ (M.baseRows (spongeCommittedRow l))
        a.preamble hdr proof.stage2Commit proof.quotientCommit
        (M.ext.toModel lu.1) (M.ext.toModel lu.2)
        (M.ext.toModel (claimsAccumulator lu.1 lu.2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem array_eq_singleton_of_size_one {α : Type} {arr : Array α} {x : α}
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

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem baseRows_congrJ1 (M : StarkModel F EF K) {com com' : Compiled.Committed K D}
    {root : D} (h : com root = com' root) :
    M.baseRows com root = M.baseRows com' root := by
  funext dims i r
  unfold StarkModel.baseRows
  rw [h]

omit [DecidableEq F] [DecidableEq EF] in
/-- `singleShardSoundJ_of_good_and_bal`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem singleShardSoundJ_of_good_and_balWith {qlog : Stark.Circuit F → ℕ} {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOkWith qlog sys proof = true)
    (hact : hdr.active = proof.active) (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hlog : hdr.logDegrees = proof.logDegrees)
    (β γ : EF)
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (hgood : ¬ ShardCFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hbal : ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
        (M.ext.toModel γ) ≠ 0) :
    SingleShardSoundJ M sys θ com pre hdr proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, st1, logs, claims⟩ := hdr
  dsimp only at hact hst1 hlog hclaims hbal ⊢
  subst hact hst1 hlog
  unfold ShardCFailJ at hgood
  push Not at hgood
  obtain ⟨V, hVball, hVok⟩ := hgood
  refine ⟨V, hVball, hVok, ?_⟩
  set U := projShard01 sys V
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
    hplain h2 hshape rfl rfl htwo hclaims V hVok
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

omit [DecidableEq F] [DecidableEq EF] in
/-- Extract `SingleShardSoundJ` from `¬ ShardCFailJ`, the round-0/1 non-vanishing of `balPoly`
on every unbalanced `w01` tuple, and the verifier's residual check `M.ext.toModel msgAcc +
M.ext.toModel (residual proof) = 0`. -/
private theorem singleShardSoundJ_of_good_and_bal {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D} {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true)
    (hact : hdr.active = proof.active) (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hlog : hdr.logDegrees = proof.logDegrees)
    (β γ : EF)
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (hgood : ¬ ShardCFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hbal : ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
        (M.ext.toModel γ) ≠ 0) :
    SingleShardSoundJ M sys θ com pre hdr proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) :=
  singleShardSoundJ_of_good_and_balWith (qlog := Stark.quotientLog) (M := M) (sys := sys) (θ := θ) (hplain := hplain) (h2 := h2) (htwo := htwo) (hshape := hshape) (hact := hact) (hst1 := hst1) (hlog := hlog) (β := β) (γ := γ) (hclaims := hclaims) (hmsgs := hmsgs) (hsumZero := hsumZero) (hgood := hgood) (hbal := hbal)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- `sums_of_batchTensorPrunedAccepts`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem sums_of_batchTensorPrunedAcceptsWith {qlog : Stark.Circuit F → ℕ} {f : ∀ x, STAns F EF D K fslots slots width x}
    (M : StarkModel F EF K) (sys : System F D) {a : BAttemptPruned F EF D}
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
  simp only [batchTensorPrunedAcceptsWith, Stark.verifyBatchTensorWith, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc
  refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensorWith, Bool.and_eq_true] at h
  exact h.2.1

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Acceptance of `batchTensorPrunedSpongeAccepts` gives the batch-level lookup-sum checks. -/
private theorem sums_of_batchTensorPrunedAccepts {f : ∀ x, STAns F EF D K fslots slots width x}
    (M : StarkModel F EF K) (sys : System F D) {a : BAttemptPruned F EF D}
    (hacc : batchTensorPrunedAccepts M sys f a = true) :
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
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true :=
  sums_of_batchTensorPrunedAcceptsWith (qlog := Stark.quotientLog) (M := M) (sys := sys) (hacc := hacc)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- `sums_of_batchTensorMultiArityPrunedAccepts`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
private theorem sums_of_batchTensorMultiArityPrunedAcceptsWith {qlog : Stark.Circuit F → ℕ}
    {f : ∀ x, STAns F EF D K fslots slots width x}
    (M : StarkModel F EF K) (sys : System F D) {a : BAttemptPruned F EF D}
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

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Acceptance of `batchTensorMultiArityPrunedAccepts` gives the batch-level lookup-sum checks. -/
private theorem sums_of_batchTensorMultiArityPrunedAccepts
    {f : ∀ x, STAns F EF D K fslots slots width x}
    (M : StarkModel F EF K) (sys : System F D) {a : BAttemptPruned F EF D}
    (hacc : batchTensorMultiArityPrunedAccepts M sys f a = true) :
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
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true :=
  sums_of_batchTensorMultiArityPrunedAcceptsWith (qlog := Stark.quotientLog) (M := M) (sys := sys) (hacc := hacc)

end WitnessPred

/-! ## 2. Binary-arity single-shard Johnson + LogUp sponge soundness -/

section BinaryJ1Sponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- `shard_goodTensorJ1_of_doomedL`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodTensorJ1_of_doomedLWith {qlog : Stark.Circuit F → ℕ} (V : Variant F EF D)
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
    (hdl : sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D) {ζ : EF}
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
    ¬ ShardCFailJ M sys θ (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩] →
        ∀ U : ShardTuple sys proof.active w01 K,
          InShardBall M sys (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
            proof.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U) →
          ((balPoly (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U)).eval
              (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨hsj, hv2, hv3, hva, hcomOf, hchk, hpow, haccP⟩ :=
    (shard_pcsTTensor_of_checkWith (qlog := qlog)) M sys hheightOk hlb hl₁ hcol hf_h hhash_eq proof mid hmid hsh htwo hR
      hlen hraw hans hc0 hc2 hc3 hcK hshape β γ acc s hβ hγ hζ h2 h3 h4 h5 hs hacc hcheck hrT hbF
      hidx hrun
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hβ' : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  subst hsh hR hβ' hγ' hacc
  have hlen' : msgs.length = 4 + (hsj.sup.params.rounds + 2) := hlen
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega), h0]; exact hdec
  have e0 : M.ext.toModel (rep M (tFieldAt chals 0)) = tFieldAt chals 0 :=
    Function.surjInv_eq M.surj _
  have e1 : M.ext.toModel (rep M (tFieldAt chals 1)) = tFieldAt chals 1 :=
    Function.surjInv_eq M.surj _
  obtain ⟨hgl, hbal⟩ := (good_and_bal_of_sdoomedTensorJ1LWith (qlog := qlog)) hfixed hθρ hdl hdec' hpre
    (by rw [hraw 2 (by omega)]; exact hhdr) hsj hlen' hchk hpow haccP
  refine ⟨fun hfail => ?_, fun h1 U hU hnb => ?_⟩
  · refine hgl ?_
    rw [e0, e1, hv2, hv3, hva] at hfail
    exact (shardCFailJ_congr
      (baseRows_congrJ1 M (hcomOf _ (.inl rfl)).symm)
      (baseRows_congrJ1 M (hcomOf _ (.inr (.inl rfl))).symm)
      fun root hroot => baseRows_congrJ1 M (hcomOf _ (.inr (.inr (.inr hroot)))).symm).mp hfail
  · rw [e0, e1]
    have hU' : InShardBall M sys (M.baseRows (comAt msgs 0)) proof.active proof.logDegrees
        proof.stage1Commit default default θ w01 U :=
      (inShardBall01_congr (baseRows_congrJ1 M (hc0 _ (.inl rfl))).symm
        (fun root hroot => (baseRows_congrJ1 M (hc0 _ (.inr hroot))).symm)).mp hU
    exact hbal h1 U hU' hnb

omit [DecidableEq F] [DecidableEq EF] in
/-- **Deterministic binary single-shard Johnson + LogUp soundness from a doomed `(msgs, chals)`
list.** -/
theorem shard_goodTensorJ1_of_doomedL (V : Variant F EF D)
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
    (hdl : sdoomedTensorJ1L M sys V θ B msgs chals)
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
    ¬ ShardCFailJ M sys θ (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩] →
        ∀ U : ShardTuple sys proof.active w01 K,
          InShardBall M sys (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
            proof.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U) →
          ((balPoly (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U)).eval
              (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) :=
  shard_goodTensorJ1_of_doomedLWith (qlog := Stark.quotientLog) (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hlb := hlb) (hθρ := hθρ) (hl₁ := hl₁) (hcol := hcol) (hf_h := hf_h) (hhash_eq := hhash_eq) (proof := proof) (m0 := m0) (mid := mid) (hmid := hmid) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hsh := hsh) (htwo := htwo) (hR := hR) (hlen := hlen) (hraw := hraw) (hans := hans) (hdl := hdl) (hc0 := hc0) (hc2 := hc2) (hc3 := hc3) (hcK := hcK) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hζ := hζ) (h0 := h0) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (hs := hs) (hacc := hacc) (hcheck := hcheck) (hrT := hrT) (hbF := hbF) (hidx := hidx) (hrun := hrun) (M := M) (sys := sys) (θ := θ) (B := B)

/-- **Concrete `c = 3 / 2` bound for binary single-shard Johnson + LogUp (`sdoomedTensorJ1L`).** -/
theorem prob_not_goodLogTensorSpongeJ1_le [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorJ1L M sys V θ B) s₀ r l) c [] ≤
      N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorJ1L hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
        hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

/-- `shard_goodTensorSpongeJ1_of_derive_verify`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodTensorSpongeJ1_of_derive_verifyWith {qlog : Stark.Circuit F → ℕ} (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B) s₀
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) := by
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
  have hdl := doomedL_of_goodLogSponge hgood ((sdoomedTensorJ1L_nilWith (qlog := qlog)))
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
  have hres := (shard_goodTensorJ1_of_doomedLWith (qlog := qlog)) M sys θ B V hfixed hheightOk hlb hθρ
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
  rw [hcom_proj] at hres
  exact hres

/-- Deterministic binary sponge shard soundness + LogUp non-vanishing from `deriveSpongeA` +
`verifyWithTensor`. -/
theorem shard_goodTensorSpongeJ1_of_derive_verify (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1L M sys V θ B) s₀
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) :=
  shard_goodTensorSpongeJ1_of_derive_verifyWith (qlog := Stark.quotientLog) (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (proof := proof) (m0 := m0) (mid := mid) (hmid := hmid) (htwo := htwo) (hder := hder) (hl' := hl') (hver := hver) (hl₁ := hl₁) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hactive := hactive) (hstage1 := hstage1) (hlogs := hlogs) (hdig := hdig) (hdigFixed := hdigFixed) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hs := hs) (hacc := hacc) (hcheck := hcheck) (s₀ := s₀) (M := M) (sys := sys) (θ := θ) (B := B)

/-- `shard_goodTensorPrunedSpongeJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodTensorPrunedSpongeJ1With {qlog : Stark.Circuit F → ℕ} (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1LWith (qlog := qlog) M sys V θ B) s₀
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    (unprune_of_checkAfterChallengesTensor_prunedWith (qlog := qlog)) M sys (spongeToFS s₀ f) pproof m0 mid hshape β γ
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
    have hshapeU : Stark.shapeOkWith qlog sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    exact (shard_goodTensorSpongeJ1_of_derive_verifyWith (qlog := qlog)) s₀ M sys θ B V hfixed hheightOk hlb hθρ
      hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver hl₁ hdec
      hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc hcheckUnp

/-- Deterministic pruned-MMCS binary sponge shard soundness + LogUp non-vanishing. -/
theorem shard_goodTensorPrunedSpongeJ1 (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1L M sys V θ B) s₀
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) :=
  shard_goodTensorPrunedSpongeJ1With (qlog := Stark.quotientLog) (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (pproof := pproof) (m0 := m0) (mid := mid) (hm0 := hm0) (hmid := hmid) (hout := hout) (hl₁ := hl₁) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hactive := hactive) (hstage1 := hstage1) (hlogs := hlogs) (hdig := hdig) (hdigFixed := hdigFixed) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hs := hs) (hacc := hacc) (hcheck := hcheck) (s₀ := s₀) (M := M) (sys := sys) (θ := θ) (B := B)

/-- Deterministic single-proof pruned binary sponge soundness + LogUp balance in the Johnson
regime. -/
theorem verifyTensorPrunedSpongeJ1_good (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1L M sys (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : CoveredPruned B a) :
    ¬ ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a := by
  simp only [verifyTensorPrunedSpongeAccepts, verifyTensorPrunedAccepts, Stark.verifyTensor,
    Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, hres⟩, hclaims, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (a.proof.withPaths #[] #[])
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (a.proof.withPaths #[] #[])
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensor M sys (a.proof.withPaths #[] #[])
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (a.proof.withPaths #[] #[])
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  obtain ⟨hgoodC, hbal⟩ := shard_goodTensorPrunedSpongeJ1 s₀ M sys θ B (singleVariant sys B) hfixed
    hheightOk hlb hθρ hgood hf a.proof (firstMessage sys a.proof a.claims) [] hm0
    (fun o ho => absurd ho List.not_mem_nil) hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck
  have hsumZero : M.ext.toModel (messagesAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual a.proof) = 0 := by
    have hmsg0 : (messagesAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
    rw [hmsg0, M.ext.map_zero, zero_add]
    exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
  intro hviol
  exact hviol (singleShardSoundJ_of_good_and_bal M sys θ hplain h2 htwo hshape rfl rfl rfl
    (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
    (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hclaims rfl hsumZero hgoodC (hbal rfl))

/-- `verifyBatchTensorPrunedSpongeJ1_good`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchTensorPrunedSpongeJ1_goodWith {qlog : Stark.Circuit F → ℕ} (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1LWith (qlog := qlog) M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B (batchFirstMessage sys a.preamble)
      (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true) (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a := by
  rintro ⟨hdr, proof, hhdr, hproof, hviol⟩
  obtain ⟨hsz, hall⟩ := (shardOkTensor_of_batchTensorPrunedAcceptsWith (qlog := qlog)) M sys hacc
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := (sums_of_batchTensorPrunedAcceptsWith (qlog := qlog)) M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall 0 hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have h0lt : 0 < B.shards := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact (headerOk_of_shardOkSWith (qlog := qlog)) sys B hshape' hactive' hlogs' (hcov.claims h hh).1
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
  obtain ⟨hgoodC, hbal⟩ := (shard_goodTensorPrunedSpongeJ1With (qlog := qlog)) s₀ M sys θ B (batchVariant sys B N) hfixed
    hheightOk hlb hθρ hgood hf proof (batchFirstMessage sys a.preamble) [observeNat 0] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck
  have hhdr1 : a.preamble.headers = #[hdr] :=
    array_eq_singleton_of_size_one (by have := hcov.shards; omega) hhdr
  have hproof1 : a.proofs = #[proof] :=
    array_eq_singleton_of_size_one (by have := hcov.shards; omega) hproof
  have hsumZero : M.ext.toModel (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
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
  exact hviol ((singleShardSoundJ_of_good_and_balWith (qlog := qlog)) M sys θ hplain h2 htwo hshape hactive hstage1 hlogs
    (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
    (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
    (hclaims 0 hdr proof hhdr hproof) hmsgs hsumZero hgoodC (hbal hhdr1))

/-- Deterministic single-shard (`B.shards = 1`) batch pruned binary sponge soundness + LogUp
balance in the Johnson regime. -/
theorem verifyBatchTensorPrunedSpongeJ1_good (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJ1L M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B (batchFirstMessage sys a.preamble)
      (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a :=
  verifyBatchTensorPrunedSpongeJ1_goodWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards1 := hshards1) (hN := hN) (hcast := hcast) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (a := a) (hout := hout) (hacc := hacc) (hcov := hcov) (s₀ := s₀) (M := M) (sys := sys) (θ := θ) (B := B)

/-- **Single-shard (`S = 1`) Johnson-regime incremental-sponge (`c = 3 / 2`) soundness + LogUp
balance for pruned `Stark.verifyTensor`** (arbitrary #circuits and #heights, beyond unique
decoding `2 ^ (-lb) < θ ^ 2`, under any joint tensor-PCS `RbrSound` bound `εpcs`). -/
theorem soundness_verifyTensorPrunedSpongeJ1 [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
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
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJ1_le s₀ M sys θ B (singleVariant sys B)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0 hθ1 hgap hL
      hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyTensorPrunedSpongeJ1_good s₀ M sys θ B hplain h2 hfixed hheightOk
    ((Nat.le_add_right _ _).trans htwo) hshards hN hcast hlb hθρ hgood hf (attempt a) hcomp hacc
    hcov hviol

/-- **Single-shard (`B.shards = 1`) Johnson-regime incremental-sponge (`c = 3 / 2`) soundness +
LogUp balance for pruned `Stark.verifyBatchTensor`** (arbitrary #circuits and #heights, beyond
unique decoding `2 ^ (-lb) < θ ^ 2`, under any joint tensor-PCS `RbrSound` bound `εpcs`). -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1 [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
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
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJ1_le s₀ M sys θ B (batchVariant sys B N)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0 hθ1 hgap hL
      hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorPrunedSpongeJ1_good s₀ M sys θ B hplain h2 hfixed hheightOk
    ((Nat.le_add_right _ _).trans htwo) hshards1 hN hcast hlb hθρ hgood hf (attempt a) hcomp hacc
    hcov hviol

end BinaryJ1Sponge

/-! ## 3. Multi-arity single-shard Johnson + LogUp sponge soundness -/

section MultiJ1Sponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- `shard_goodTensorMultiJ1_of_doomedL`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodTensorMultiJ1_of_doomedLWith {qlog : Stark.Circuit F → ℕ} (V : Variant F EF D)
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
    (hdl : sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D) {ζ : EF}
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
    ¬ ShardCFailJ M sys θ (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩] →
        ∀ U : ShardTuple sys proof.active w01 K,
          InShardBall M sys (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
            proof.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U) →
          ((balPoly (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U)).eval
              (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨hsj, hv2, hv3, hva, hcomOf, hchk, hpow, haccP⟩ :=
    (shard_pcsTTensorMulti_of_checkWith (qlog := qlog)) M sys hcap hheightOk hlb hl₁ hcol hf_h hhash_eq proof mid hmid
      hsh htwo hR hlen hraw hans hc0 hc2 hc3 hcK hshape β γ acc s hβ hγ hζ h2 h3 h4 h5 hs hacc
      hcheck hrT hbF hidx hrun
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hβ' : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  subst hsh hR hβ' hγ' hacc
  have hlen' : msgs.length = 4 + ((hsj.sup.paramsMulti hcap).rounds + 2) := hlen
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega), h0]; exact hdec
  have e0 : M.ext.toModel (rep M (tFieldAt chals 0)) = tFieldAt chals 0 :=
    Function.surjInv_eq M.surj _
  have e1 : M.ext.toModel (rep M (tFieldAt chals 1)) = tFieldAt chals 1 :=
    Function.surjInv_eq M.surj _
  obtain ⟨hgl, hbal⟩ := (good_and_bal_of_sdoomedTensorMultiJ1LWith (qlog := qlog)) hfixed hθρ hdl hdec' hpre
    (by rw [hraw 2 (by omega)]; exact hhdr) hsj hlen' hchk hpow haccP
  refine ⟨fun hfail => ?_, fun h1 U hU hnb => ?_⟩
  · refine hgl ?_
    rw [e0, e1, hv2, hv3, hva] at hfail
    exact (shardCFailJ_congr
      (baseRows_congrJ1 M (hcomOf _ (.inl rfl)).symm)
      (baseRows_congrJ1 M (hcomOf _ (.inr (.inl rfl))).symm)
      fun root hroot => baseRows_congrJ1 M (hcomOf _ (.inr (.inr (.inr hroot)))).symm).mp hfail
  · rw [e0, e1]
    have hU' : InShardBall M sys (M.baseRows (comAt msgs 0)) proof.active proof.logDegrees
        proof.stage1Commit default default θ w01 U :=
      (inShardBall01_congr (baseRows_congrJ1 M (hc0 _ (.inl rfl))).symm
        (fun root hroot => (baseRows_congrJ1 M (hc0 _ (.inr hroot))).symm)).mp hU
    exact hbal h1 U hU' hnb

omit [DecidableEq F] [DecidableEq EF] in
/-- **Deterministic multi-arity single-shard Johnson + LogUp soundness from a doomed
`(msgs, chals)` list.** -/
theorem shard_goodTensorMultiJ1_of_doomedL (V : Variant F EF D)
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
    (hdl : sdoomedTensorMultiJ1L M sys hcap V θ B msgs chals)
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
    ¬ ShardCFailJ M sys θ (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩] →
        ∀ U : ShardTuple sys proof.active w01 K,
          InShardBall M sys (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
            proof.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U) →
          ((balPoly (allTupleItems M sys pre
            ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ U)).eval
              (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) :=
  shard_goodTensorMultiJ1_of_doomedLWith (qlog := Stark.quotientLog) (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hlb := hlb) (hθρ := hθρ) (hl₁ := hl₁) (hcol := hcol) (hf_h := hf_h) (hhash_eq := hhash_eq) (proof := proof) (m0 := m0) (mid := mid) (hmid := hmid) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hsh := hsh) (htwo := htwo) (hR := hR) (hlen := hlen) (hraw := hraw) (hans := hans) (hdl := hdl) (hc0 := hc0) (hc2 := hc2) (hc3 := hc3) (hcK := hcK) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hζ := hζ) (h0 := h0) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (hs := hs) (hacc := hacc) (hcheck := hcheck) (hrT := hrT) (hbF := hbF) (hidx := hidx) (hrun := hrun) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

/-- **Concrete `c = 3 / 2` bound for multi-arity single-shard Johnson + LogUp
(`sdoomedTensorMultiJ1L`).** -/
theorem prob_not_goodLogTensorMultiSpongeJ1_le [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJ1L M sys hcap V θ B) s₀ r l) c [] ≤
      N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJ1L hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
        hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

/-- `shard_goodTensorMultiSpongeJ1_of_derive_verify`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodTensorMultiSpongeJ1_of_derive_verifyWith {qlog : Stark.Circuit F → ℕ} (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B) s₀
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) := by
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
  have hdl := doomedL_of_goodLogSponge hgood ((sdoomedTensorMultiJ1L_nilWith (qlog := qlog)))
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
  have hres := (shard_goodTensorMultiJ1_of_doomedLWith (qlog := qlog)) M sys hcap θ B V hfixed hheightOk hlb hθρ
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
  rw [hcom_proj] at hres
  exact hres

/-- Deterministic multi-arity sponge shard soundness + LogUp non-vanishing from `deriveSpongeA` +
`verifyWithTensor`. -/
theorem shard_goodTensorMultiSpongeJ1_of_derive_verify (V : Variant F EF D)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1L M sys hcap V θ B) s₀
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
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) :=
  shard_goodTensorMultiSpongeJ1_of_derive_verifyWith (qlog := Stark.quotientLog) (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (proof := proof) (m0 := m0) (mid := mid) (hmid := hmid) (htwo := htwo) (hder := hder) (hl' := hl') (hver := hver) (hl₁ := hl₁) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hactive := hactive) (hstage1 := hstage1) (hlogs := hlogs) (hdig := hdig) (hdigFixed := hdigFixed) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hs := hs) (hacc := hacc) (hcheck := hcheck) (s₀ := s₀) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

/-- `shard_goodTensorMultiPrunedSpongeJ1`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodTensorMultiPrunedSpongeJ1With {qlog : Stark.Circuit F → ℕ} (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap V θ B) s₀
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    (unprune_of_checkAfterChallengesTensorMultiArity_prunedWith (qlog := qlog)) M sys hcap (spongeToFS s₀ f) pproof m0
      mid hshape β γ acc s hγ hs hcheck
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid := by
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
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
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
    exact (shard_goodTensorMultiSpongeJ1_of_derive_verifyWith (qlog := qlog)) s₀ M sys hcap θ B V hfixed hheightOk hlb
      hθρ hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver
      hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc
      hcheckUnp

/-- Deterministic pruned-MMCS multi-arity sponge shard soundness + LogUp non-vanishing. -/
theorem shard_goodTensorMultiPrunedSpongeJ1 (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1L M sys hcap V θ B) s₀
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
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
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
    ¬ ShardCFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (pre.headers = #[hdr] →
        ∀ U : ShardTuple sys hdr.active w01 K,
          InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
            hdr.stage1Commit default default θ w01 U →
          ¬ Balanced (allTupleItems M sys pre hdr U) →
          ((balPoly (allTupleItems M sys pre hdr U)).eval (C (M.ext.toModel β))).eval
            (M.ext.toModel γ) ≠ 0) :=
  shard_goodTensorMultiPrunedSpongeJ1With (qlog := Stark.quotientLog) (V := V) (hfixed := hfixed) (hheightOk := hheightOk) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (pproof := pproof) (m0 := m0) (mid := mid) (hm0 := hm0) (hmid := hmid) (hout := hout) (hl₁ := hl₁) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hactive := hactive) (hstage1 := hstage1) (hlogs := hlogs) (hdig := hdig) (hdigFixed := hdigFixed) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hs := hs) (hacc := hacc) (hcheck := hcheck) (s₀ := s₀) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

/-- `verifyTensorMultiArityPrunedSpongeJ1_good`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyTensorMultiArityPrunedSpongeJ1_goodWith {qlog : Stark.Circuit F → ℕ} (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true)
    (hcov : CoveredPruned B a) :
    ¬ ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a := by
  simp only [verifyTensorMultiArityPrunedSpongeAcceptsWith, verifyTensorMultiArityPrunedAcceptsWith,
    Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, hres⟩, hclaims, hcheck⟩ := hacc
  have hhdr := (headerOk_of_shapeOkSWith (qlog := qlog)) sys B hshape hcov.claims hcov.claim_len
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
  obtain ⟨hgoodC, hbal⟩ := (shard_goodTensorMultiPrunedSpongeJ1With (qlog := qlog)) s₀ M sys hcap θ B
    (singleVariant sys B) hfixed hheightOk hlb hθρ hgood hf a.proof
    (firstMessage sys a.proof a.claims) [] hm0 (fun o ho => absurd ho List.not_mem_nil) hout
    (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck
  have hsumZero : M.ext.toModel (messagesAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual a.proof) = 0 := by
    have hmsg0 : (messagesAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
    rw [hmsg0, M.ext.map_zero, zero_add]
    exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
  intro hviol
  exact hviol ((singleShardSoundJ_of_good_and_balWith (qlog := qlog)) M sys θ hplain h2 htwo hshape rfl rfl rfl
    (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
    (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hclaims rfl hsumZero hgoodC (hbal rfl))

/-- Deterministic single-proof pruned multi-arity sponge soundness + LogUp balance in the Johnson
regime. -/
theorem verifyTensorMultiArityPrunedSpongeJ1_good (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1L M sys hcap (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : CoveredPruned B a) :
    ¬ ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a :=
  verifyTensorMultiArityPrunedSpongeJ1_goodWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards := hshards) (hN := hN) (hcast := hcast) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (a := a) (hout := hout) (hacc := hacc) (hcov := hcov) (s₀ := s₀) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

/-- `verifyBatchTensorMultiArityPrunedSpongeJ1_good`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchTensorMultiArityPrunedSpongeJ1_goodWith {qlog : Stark.Circuit F → ℕ}
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a := by
  rintro ⟨hdr, proof, hhdr, hproof, hviol⟩
  obtain ⟨hsz, hall⟩ := (shardOkTensorMultiArity_of_batchPrunedAcceptsWith (qlog := qlog)) M sys hacc
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := (sums_of_batchTensorMultiArityPrunedAcceptsWith (qlog := qlog)) M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall 0 hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have h0lt : 0 < B.shards := by omega
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact (headerOk_of_shardOkSWith (qlog := qlog)) sys B hshape' hactive' hlogs' (hcov.claims h hh).1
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
  obtain ⟨hgoodC, hbal⟩ := (shard_goodTensorMultiPrunedSpongeJ1With (qlog := qlog)) s₀ M sys hcap θ B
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
  have hhdr1 : a.preamble.headers = #[hdr] :=
    array_eq_singleton_of_size_one (by have := hcov.shards; omega) hhdr
  have hproof1 : a.proofs = #[proof] :=
    array_eq_singleton_of_size_one (by have := hcov.shards; omega) hproof
  have hsumZero : M.ext.toModel (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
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
  exact hviol ((singleShardSoundJ_of_good_and_balWith (qlog := qlog)) M sys θ hplain h2 htwo hshape hactive hstage1 hlogs
    (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
    (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
    (hclaims 0 hdr proof hhdr hproof) hmsgs hsumZero hgoodC (hbal hhdr1))

/-- Deterministic single-shard (`B.shards = 1`) batch pruned multi-arity sponge soundness + LogUp
balance in the Johnson regime. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJ1_good
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1L M sys hcap (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f a :=
  verifyBatchTensorMultiArityPrunedSpongeJ1_goodWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards1 := hshards1) (hN := hN) (hcast := hcast) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (a := a) (hout := hout) (hacc := hacc) (hcov := hcov) (s₀ := s₀) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

/-- **Single-shard (`S = 1`) Johnson-regime incremental-sponge (`c = 3 / 2`) soundness + LogUp
balance for pruned `Stark.verifyTensorMultiArity`** (arbitrary #circuits and #heights, beyond
unique decoding `2 ^ (-lb) < θ ^ 2`, under any joint multi-arity tensor-PCS `RbrSound` bound
`εpcs`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1 [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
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
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ1_le s₀ M sys hcap θ B (singleVariant sys B)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0 hθ1 hgap hL
      hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyTensorMultiArityPrunedSpongeJ1_good s₀ M sys hcap θ B hplain h2 hfixed hheightOk
    ((Nat.le_add_right _ _).trans htwo) hshards hN hcast hlb hθρ hgood hf (attempt a) hcomp hacc
    hcov hviol

/-- **Single-shard (`B.shards = 1`) Johnson-regime incremental-sponge (`c = 3 / 2`) soundness +
LogUp balance for pruned `Stark.verifyBatchTensorMultiArity`** (arbitrary #circuits and #heights,
beyond unique decoding `2 ^ (-lb) < θ ^ 2`, under any joint multi-arity tensor-PCS `RbrSound`
bound `εpcs`). -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ1 [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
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
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ1_le s₀ M sys hcap θ B (batchVariant sys B N)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0 hθ1 hgap hL
      hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorMultiArityPrunedSpongeJ1_good s₀ M sys hcap θ B hplain h2 hfixed hheightOk
    ((Nat.le_add_right _ _).trans htwo) hshards1 hN hcast hlb hθρ hgood hf (attempt a) hcomp hacc
    hcov hviol

end MultiJ1Sponge

end Cryptix.CertiFRI.Exec.Stark
