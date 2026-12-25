import CryptixProofs.CertiFRI.P3.CompleteFinal
import Cryptix.CertiFRI.MultiArity

/-!
# The final completeness theorems at the production profiles

`verifyBytesPinned_complete_final` and `verifyBytes_complete_final` (`P3/CompleteFinal.lean`) at
the profiles of the soundness theorems, with the profile's constants (`zk = false`, the pinning
flag, the folding arity, the FRI parameters) evaluated and the proof-of-work cost written out:

* `verifyBytesPinned_complete_final_v6`: the binary pinned profile `v6PinnedProfile B r` at
  `FriParams.v6Binary` (`logBlowup 2`, `128` queries, no commit proof of work, query proof of
  work `20`, binary folding), the parameters of `verifyBytesPinned_soundness_v6_569_keyed_checked`;
  the cost of the searches is `Σ_h (friSamples · 3 · rejE + powFail W 20)` over the shards;
* `verifyBytes_complete_final_oneShard`: one shard without pinning at FRI parameters with
  folding arity above two and no commit proof of work; the cost is
  `friSamples · 3 · rejE + powFail W queryPowBits` for the single shard;
* `verifyBytes_complete_final_ep1Balanced` (`powFail W 28`) and
  `verifyBytes_complete_final_ep1UltraZk` (`powFail W 30`), at the parameters of
  `verifyBytes_oneShard_soundness_ep1{Balanced,UltraZk}_keyed`.

`rejE = rejectProb 256` bounds the chance that one extension sample of the opening prover
exhausts its rejection-sampling fuel, and `powFail W b = (1 - 2 ^ -b) ^ W` the chance that a
search over `W` candidates at difficulty `b`, `0 < b ≤ 64`, finds no witness.
-/

namespace Cryptix.CertiFRI.FriParams

/-- The binary FRI parameters of the `v6` pinned profile: blowup `4` (`logBlowup = 2`), folding
by two, final polynomial of one coefficient, `128` queries, no commit proof of work and a
`20`-bit query proof of work. -/
def v6Binary : FriParams where
  logBlowup := 2
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitPowBits := 0
  queryPowBits := 20

end Cryptix.CertiFRI.FriParams

namespace Cryptix.CertiFRI.P3.CompleteFinal

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunPow Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound GoldilocksExt3 PowSearch
  PowProgram HonestRunIdeal

/-! ## The profiles -/

/-- **The binary pinned profile** with bounds `B`: `FriParams.v6Binary`, Johnson list size `5`,
not hiding, stage-1 pinning, the statement checks on, and `reject` for the inactive fixed
traces. -/
def v6PinnedProfile (B : BatchBounds) (reject : Bool) : Profile where
  fri := FriParams.v6Binary
  bounds := B
  listSize := 5
  zk := false
  rejectInactivePreprocessed := reject
  stage1Pinning := true
  statementChecks := true

/-- **The one-shard profile without pinning** at the FRI parameters `fri`, Johnson list size
`L` and bounds `B` (made one shard and no messages by `Profile.oneShard`): not hiding, the
statement checks on, and `reject` for the inactive fixed traces. -/
def oneShardProfile (fri : FriParams) (L : ℕ) (B : BatchBounds) (reject : Bool) : Profile :=
  Profile.oneShard
    { fri := fri, bounds := B, listSize := L, zk := false, rejectInactivePreprocessed := reject,
      stage1Pinning := false, statementChecks := true }

/-- The `EP1` balanced profile of one shard: `FriParams.compact400KBBalanced`, `L = 8`. -/
def ep1BalancedProfile (B : BatchBounds) (reject : Bool) : Profile :=
  oneShardProfile FriParams.compact400KBBalanced 8 B reject

/-- The `EP1` ultra-compact profile of one shard, non-hiding shape:
`FriParams.ultraCompact400KBZk`, `L = 10`. -/
def ep1UltraZkProfile (B : BatchBounds) (reject : Bool) : Profile :=
  oneShardProfile FriParams.ultraCompact400KBZk 10 B reject

/-! ## The cost of the searches -/

theorem powFail_zero (W : ℕ) : powFail W 0 = 0 := by
  simp [powFail]

/-- Without commit proof of work, the cost of an opening transcript is that of its samples and
of the query search. -/
theorem friCost_of_commitPowBits {W : ℕ} {m : Bool} {params : FriParams} (shape : ClaimShape)
    (h0 : params.commitPowBits = 0) :
    friCost W m params shape =
      (friSamples m params shape : ℝ) * (3 * rejE) + powFail W params.queryPowBits := by
  simp [friCost, h0, powFail_zero]

theorem shards_size_le_of_preambleChecks {P : Profile} {sys : System Goldilocks Digest}
    {bw : BatchWitness Goldilocks} (h : witnessPreambleChecks P sys bw = true) :
    bw.shards.size ≤ P.bounds.shards := by
  simp only [witnessPreambleChecks, Admissible.preambleCoveredOk, witnessPreamble,
    Array.size_map, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-! ## The binary pinned profile -/

/-- **Completeness at the binary pinned profile**: `verifyBytesPinned_complete_final` at
`v6PinnedProfile B reject`, with the cost of the searches `Σ_h (friSamples · 3 · rejE +
powFail W 20)`. -/
theorem verifyBytesPinned_complete_final_v6 (B : BatchBounds) (reject : Bool)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : decide (sys.fri = FriParams.v6Binary) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOk sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPinnedPreambleChecks (v6PinnedProfile B reject) sys bw = true)
    (hadm : Model.statementOk sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    prob (fun b _ => b = false)
        (honestRunPowC sys T key bw (v6PinnedProfile B reject) (candsOf W) GM) [] ≤
      idealPinned sys T bw +
        ∑ h : Fin bw.shards.size,
          ((friSamples false FriParams.v6Binary (starkShapePinned sys 3 (bw.shardAt h).active
            (bw.shardAt h).logDegrees) : ℝ) * (3 * rejE) + powFail W 20) +
        collisionBound (runQueries bw.shards.size + powQueries sys bw W false) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowC sys T key bw (v6PinnedProfile B reject) (candsOf W) GM).run GT = true →
        (v6PinnedProfile B reject).verifyBytesPinnedOf (mix GM GT) vkBytes
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch (v6PinnedProfile B reject) (mix GM GT) key sys T
            bw (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hfri' : sys.fri = FriParams.v6Binary := of_decide_eq_true hfri
  obtain ⟨-, hprob, hend⟩ := verifyBytesPinned_complete_final (v6PinnedProfile B reject) hk hs
    hfri rfl rfl hfixed hrank hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre
    (by simp [Profile.statementAdmitted, v6PinnedProfile, hadm]) hwire hcw hzeros hbal W hW1 hW
    GM hcommit
  refine ⟨le_of_le_of_eq hprob ?_, hend⟩
  have hcost : powCost sys bw W (v6PinnedProfile B reject).multiArity =
      ∑ h : Fin bw.shards.size,
        ((friSamples false FriParams.v6Binary (starkShapePinned sys 3 (bw.shardAt h).active
          (bw.shardAt h).logDegrees) : ℝ) * (3 * rejE) + powFail W 20) := by
    unfold powCost
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hfri', friCost_of_commitPowBits _ rfl]
    rfl
  rw [hcost]
  rfl

/-! ## One shard without pinning -/

/-- **Completeness at a one-shard profile without pinning**: `verifyBytes_complete_final` at
`oneShardProfile fri L B reject`, for FRI parameters folding by more than two and without commit
proof of work. The witness has a single shard (`witnessPreambleChecks` bounds the shards by `1`),
and the cost of its searches is `friSamples · 3 · rejE + powFail W fri.queryPowBits`. -/
theorem verifyBytes_complete_final_oneShard (fri : FriParams) (L : ℕ) (B : BatchBounds)
    (reject : Bool) (hma : 1 < fri.maxLogArity) (hcp : fri.commitPowBits = 0)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = fri) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks (oneShardProfile fri L B reject) sys bw = true)
    (hadm : Model.statementOk sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false)
          (honestRunPowUC sys T key bw (oneShardProfile fri L B reject) (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true fri (starkShape sys 3 (bw.shardAt 0).active
            (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) + powFail W fri.queryPowBits) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw (oneShardProfile fri L B reject) (candsOf W) GM).run GT =
          true →
        (oneShardProfile fri L B reject).verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU (oneShardProfile fri L B reject) (mix GM GT) key sys T
            bw (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hfri' : sys.fri = fri := of_decide_eq_true hfri
  have hma' : (oneShardProfile fri L B reject).multiArity = true := by
    simp [Profile.multiArity, oneShardProfile, Profile.oneShard, hma]
  have hsz : bw.shards.size = 1 := by
    have := shards_size_le_of_preambleChecks hpre
    simp only [oneShardProfile, Profile.oneShard] at this
    simp only [bne_iff_ne, ne_eq] at hS
    omega
  obtain ⟨-, hprob, hend⟩ := verifyBytes_complete_final (oneShardProfile fri L B reject) hk hs
    hfri rfl rfl hfixed hrank hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre
    (by simp [Profile.statementAdmitted, oneShardProfile, Profile.oneShard, hadm]) hwire hcw
    hzeros hbal W hW1 hW GM hcommit
  refine ⟨hsz, le_of_le_of_eq hprob ?_, hend⟩
  have hcost : powCostU sys bw W (oneShardProfile fri L B reject).multiArity =
      (friSamples true fri (starkShape sys 3 (bw.shardAt 0).active
        (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) + powFail W fri.queryPowBits := by
    unfold powCostU
    rw [hma', Fin.sum_univ_eq_sum_range (fun i => friCost W true sys.fri
      (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt i).active (bw.shardAt i).logDegrees)) bw.shards.size, hsz,
      Finset.sum_range_one, hfri', friCost_of_commitPowBits _ hcp]
    rfl
  rw [hcost, hma', hsz]

/-- **Completeness at the `EP1` balanced profile of one shard**: `FriParams.compact400KBBalanced`
(`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`), with the cost of the
searches `friSamples · 3 · rejE + powFail W 28`. -/
theorem verifyBytes_complete_final_ep1Balanced (B : BatchBounds) (reject : Bool)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.compact400KBBalanced) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks (ep1BalancedProfile B reject) sys bw = true)
    (hadm : Model.statementOk sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false)
          (honestRunPowUC sys T key bw (ep1BalancedProfile B reject) (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true FriParams.compact400KBBalanced (starkShape sys 3
            (bw.shardAt 0).active (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) +
            powFail W 28) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw (ep1BalancedProfile B reject) (candsOf W) GM).run GT =
          true →
        (ep1BalancedProfile B reject).verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU (ep1BalancedProfile B reject) (mix GM GT) key sys T
            bw (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true :=
  verifyBytes_complete_final_oneShard FriParams.compact400KBBalanced 8 B reject (by decide) rfl
    hk hs hfri hfixed hrank hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire
    hcw hzeros hbal W hW1 hW GM hcommit

/-- **Completeness at the `EP1` ultra-compact profile of one shard**, non-hiding shape:
`FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity up
to `8`), with the cost of the searches `friSamples · 3 · rejE + powFail W 30`. -/
theorem verifyBytes_complete_final_ep1UltraZk (B : BatchBounds) (reject : Bool)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.ultraCompact400KBZk) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks (ep1UltraZkProfile B reject) sys bw = true)
    (hadm : Model.statementOk sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false)
          (honestRunPowUC sys T key bw (ep1UltraZkProfile B reject) (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true FriParams.ultraCompact400KBZk (starkShape sys 3
            (bw.shardAt 0).active (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) +
            powFail W 30) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw (ep1UltraZkProfile B reject) (candsOf W) GM).run GT =
          true →
        (ep1UltraZkProfile B reject).verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (witnessClaims bw)) (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU (ep1UltraZkProfile B reject) (mix GM GT) key sys T
            bw (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true :=
  verifyBytes_complete_final_oneShard FriParams.ultraCompact400KBZk 10 B reject (by decide) rfl
    hk hs hfri hfixed hrank hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire
    hcw hzeros hbal W hW1 hW GM hcommit

end Cryptix.CertiFRI.P3.CompleteFinal
