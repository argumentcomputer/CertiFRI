import CryptixProofs.CertiFRI.P3.CompleteFinalFast

/-!
# Completeness of one shard at the profiles of the one-shard soundness theorems

The one-shard soundness theorems (`verifyBytes_oneShard_soundness_*`) are stated for every profile
`P` with `P.bounds.shards = 1` and the preset's FRI parameters; the batch may carry up to
`P.bounds.messages` messages. The theorems here are the completeness counterparts for the same
class of profiles: `verifyBytes_complete_final` (`P3/CompleteFinal.lean`) for a profile of one
shard without pinning, not hiding, folding by more than two and without commit proof of work, with
the cost of the searches written out. The messages of the witness are bounded by the profile's
own `P.bounds.messages` through `witnessPreambleChecks P sys bw`.

* `verifyBytes_complete_final_oneShard_profile`: any such profile; the cost of the searches is
  `friSamples · 3 · rejE + powFail W P.fri.queryPowBits` for the single shard;
* `verifyBytes_complete_final_ep1Balanced_profile` (`powFail W 28`),
  `verifyBytes_complete_final_ep1UltraZk_profile` (`powFail W 30`),
  `verifyBytes_complete_final_ep1Fast_profile` (`powFail W 24`): at
  `P.fri = FriParams.compact400KBBalanced`, `ultraCompact400KBZk`, `compact400KBFast`.
-/

namespace Cryptix.CertiFRI.P3.CompleteFinal

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunPow Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound GoldilocksExt3 PowSearch
  PowProgram HonestRunIdeal

/-- **Completeness at a profile of one shard without pinning**, with any message bound:
`verifyBytes_complete_final` at a profile `P` with `P.bounds.shards = 1`, not hiding, without
pinning, folding by more than two and without commit proof of work. The witness has a single
shard and at most `P.bounds.messages` messages (`witnessPreambleChecks`), and the cost of its
searches is `friSamples · 3 · rejE + powFail W P.fri.queryPowBits`. -/
theorem verifyBytes_complete_final_oneShard_profile {P : Profile}
    (hshards1 : P.bounds.shards = 1) (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    (hma : 1 < P.fri.maxLogArity) (hcp : P.fri.commitPowBits = 0)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = P.fri) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks P sys bw = true)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false) (honestRunPowUC sys T key bw P (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true P.fri (starkShape sys 3 (bw.shardAt 0).active
            (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) + powFail W P.fri.queryPowBits) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw P (candsOf W) GM).run GT = true →
        P.verifyBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hfri' : sys.fri = P.fri := of_decide_eq_true hfri
  have hma' : P.multiArity = true := by
    simp [Profile.multiArity, hma]
  have hsz : bw.shards.size = 1 := by
    have := shards_size_le_of_preambleChecks hpre
    rw [hshards1] at this
    simp only [bne_iff_ne, ne_eq] at hS
    omega
  obtain ⟨-, hprob, hend⟩ := verifyBytes_complete_final P hk hs hfri hzk hpin hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire hcw hzeros hbal W hW1 hW
    GM hcommit
  refine ⟨hsz, le_of_le_of_eq hprob ?_, hend⟩
  have hcost : powCostU sys bw W P.multiArity =
      (friSamples true P.fri (starkShape sys 3 (bw.shardAt 0).active
        (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) + powFail W P.fri.queryPowBits := by
    unfold powCostU
    rw [hma', Fin.sum_univ_eq_sum_range (fun i => friCost W true sys.fri
      (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt i).active (bw.shardAt i).logDegrees)) bw.shards.size, hsz,
      Finset.sum_range_one, hfri', friCost_of_commitPowBits _ hcp]
    rfl
  rw [hcost, hma', hsz]

/-- **Completeness at `FriParams.compact400KBBalanced` for one shard**, for every profile of one
shard at those parameters, not hiding and without pinning, with any message bound: the cost of
the searches is `friSamples · 3 · rejE + powFail W 28`. -/
theorem verifyBytes_complete_final_ep1Balanced_profile {P : Profile}
    (hshards1 : P.bounds.shards = 1) (hfriP : P.fri = FriParams.compact400KBBalanced)
    (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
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
    (hpre : witnessPreambleChecks P sys bw = true)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false) (honestRunPowUC sys T key bw P (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true FriParams.compact400KBBalanced (starkShape sys 3
            (bw.shardAt 0).active (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) +
            powFail W 28) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw P (candsOf W) GM).run GT = true →
        P.verifyBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyBytes_complete_final_oneShard_profile hshards1 hzk hpin
    (by rw [hfriP]; decide) (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire hcw hzeros hbal W hW1 hW
    GM hcommit
  rw [hfriP] at h
  exact h

/-- **Completeness at `FriParams.ultraCompact400KBZk` for one shard** (non-hiding shape), for
every profile of one shard at those parameters, not hiding and without pinning, with any message
bound: the cost of the searches is `friSamples · 3 · rejE + powFail W 30`. -/
theorem verifyBytes_complete_final_ep1UltraZk_profile {P : Profile}
    (hshards1 : P.bounds.shards = 1) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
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
    (hpre : witnessPreambleChecks P sys bw = true)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false) (honestRunPowUC sys T key bw P (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true FriParams.ultraCompact400KBZk (starkShape sys 3
            (bw.shardAt 0).active (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) +
            powFail W 30) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw P (candsOf W) GM).run GT = true →
        P.verifyBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyBytes_complete_final_oneShard_profile hshards1 hzk hpin
    (by rw [hfriP]; decide) (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire hcw hzeros hbal W hW1 hW
    GM hcommit
  rw [hfriP] at h
  exact h

/-- **Completeness at `FriParams.compact400KBFast` for one shard**, for every profile of one shard
at those parameters, not hiding and without pinning, with any message bound: the cost of the
searches is `friSamples · 3 · rejE + powFail W 24`. -/
theorem verifyBytes_complete_final_ep1Fast_profile {P : Profile}
    (hshards1 : P.bounds.shards = 1) (hfriP : P.fri = FriParams.compact400KBFast)
    (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : decide (sys.fri = FriParams.compact400KBFast) = true)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (bw : BatchWitness Goldilocks) (hS : (bw.shards.size != 0) = true)
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcount : shardCountOk bw = true) (hmw : messagesWireOkB bw.messages = true)
    (hpre : witnessPreambleChecks P sys bw = true)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (W : ℕ) (hW1 : 1 ≤ W) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    bw.shards.size = 1 ∧
      prob (fun b _ => b = false) (honestRunPowUC sys T key bw P (candsOf W) GM) [] ≤
        idealUnpinned sys T bw +
          ((friSamples true FriParams.compact400KBFast (starkShape sys 3
            (bw.shardAt 0).active (bw.shardAt 0).logDegrees) : ℝ) * (3 * rejE) +
            powFail W 24) +
          collisionBound (runQueries 1 + powQueriesU sys bw W true) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw P (candsOf W) GM).run GT = true →
        P.verifyBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyBytes_complete_final_oneShard_profile hshards1 hzk hpin
    (by rw [hfriP]; decide) (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm hwire hcw hzeros hbal W hW1 hW
    GM hcommit
  rw [hfriP] at h
  exact h

end Cryptix.CertiFRI.P3.CompleteFinal
