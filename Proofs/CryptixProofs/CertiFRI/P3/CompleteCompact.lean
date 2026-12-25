import CryptixProofs.CertiFRI.P3.CompleteFinalOneShard
import CryptixProofs.CertiFRI.P3.HonestCompact
import CryptixProofs.CertiFRI.P3.BatchRoundTrip
import CryptixProofs.CertiFRI.P3.CompactOracle

/-!
# Completeness of the compact verifier read as a batch of one shard

`Profile.verifyCompactBytes` (`Cryptix/CertiFRI/P3/Compact.lean`) decodes compact bytes for the key's
layout, forms the batch of one shard they describe with no messages (`oneShardBatch`), and checks
its bincode encoding with `Profile.verifyBytes`. Its completeness follows from that of the bincode
verifier (`verifyBytes_complete_final_oneShard_profile`, `P3/CompleteFinalOneShard.lean`) and two
facts about the honest proof:

* the honest batch of one shard without messages is the batch of one shard its proof and claims
  describe (`honestBytesBatchU_eq_oneShardBatch`);
* the honest shard proof fits the compact layout of the key (`compactFits_honestShardProofUnpinned`,
  `P3/HonestCompact.lean`), so the compact decoder reads back its compact encoding
  (`decodeCompactV6_encodeCompactV6`, `P3/CompactRoundTrip.lean`).

The honest compact proof is the proof of the single shard of the honest batch
(`honestCompactU`). The theorems take the hypotheses of the one-shard bincode theorems, and in
addition: the batch has no messages (the compact format carries none), and the runnable check of
the compact layout on every shard (`allCompactOk`: multi-proofs fit a `u32` count, no inactive
fixed trace is taller than the tallest active trace).

* `verifyCompactBytes_complete_final_oneShard_profile`: any profile of one shard without pinning,
  not hiding, folding by more than two, without commit proof of work;
* `verifyCompactBytes_complete_final_ep1Balanced_profile` (`powFail W 28`),
  `verifyCompactBytes_complete_final_ep1UltraZk_profile` (`powFail W 30`),
  `verifyCompactBytes_complete_final_ep1Fast_profile` (`powFail W 24`).
-/

namespace Cryptix.CertiFRI.P3.CompleteFinal

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunPow Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound GoldilocksExt3 PowSearch
  PowProgram HonestRunIdeal Cryptix.CertiFRI.P3.HonestCompact

/-- The runnable check of the compact layout on every shard of the witness. -/
def allCompactOk (sys : System Goldilocks Digest) (bw : BatchWitness Goldilocks) : Bool :=
  bw.shards.all (compactWitnessOk sys)

/-- **The honest compact proof**: the proof of the first shard of the honest batch without
pinning. -/
noncomputable def honestCompactU (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) : ShardProof :=
  (honestBytesBatchU P G key sys T bw grind).proofs.getD 0 emptyShardProof

theorem witnessClaims_single (w : ShardWitness Goldilocks)
    (ms : Array (BatchMessage Goldilocks)) :
    witnessClaims (⟨#[w], ms⟩ : BatchWitness Goldilocks) = w.claims := by
  simp [witnessClaims]

/-- **The honest batch of one shard without messages is the batch of one shard of its proof.** -/
theorem honestBytesBatchU_eq_oneShardBatch (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)
    (hsz : bw.shards.size = 1) (hmsg : bw.messages = #[]) :
    honestBytesBatchU P G key sys T bw grind =
      oneShardBatch (witnessClaims bw) (honestCompactU P G key sys T bw grind) := by
  obtain ⟨shards, ms⟩ := bw
  simp only at hsz hmsg
  subst hmsg
  obtain ⟨w, rfl⟩ : ∃ w, shards = #[w] :=
    ⟨shards[0], Array.ext (by simp [hsz]) fun i h1 _ => by
      have : i = 0 := by omega
      subst this
      rfl⟩
  rw [witnessClaims_single]
  rfl

theorem shardAt_mem_all {f : ShardWitness Goldilocks → Bool} {bw : BatchWitness Goldilocks}
    (h : bw.shards.all f = true) (hsz : bw.shards.size = 1) : f (bw.shardAt 0) = true :=
  forall_shardAt_of_all h 0 (by omega)

/-- **The honest compact proof fits the compact layout of the key.** -/
theorem compactFits_honestCompactU (P : Profile) (hma : P.multiArity = true)
    (G : DomainSep.KeyedInput → Digest) {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) (hrank : rankOk sys = true) (T : FixedTrace Goldilocks)
    (hT : fixedTraceOk sys T = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (bw : BatchWitness Goldilocks) (hsz : bw.shards.size = 1) (hw : allShardsOk sys bw = true)
    (hpcs : allPcsShapeOkU sys bw = true) (hcomp : allCompactOk sys bw = true)
    (hwire : honestWireOk sys bw = true) (grind : ChallengerState → ℕ → Goldilocks) :
    CompactFits key.compactShape (honestCompactU P G key sys T bw grind) := by
  have hwire0 := (honestWireOk_spec hwire).2.2.1 0 (by omega)
  unfold honestCompactU honestBytesBatchU honestBatch
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · rw [Option.getD_some]
    unfold honestShardU
    rw [hma]
    exact compactFits_honestShardProofUnpinned hs hrank T hT hiff (shardAt_mem_all hw hsz)
      (shardAt_mem_all hpcs hsz) (shardAt_mem_all hcomp hsz) hwire0 _ _ _ _ _ _ _ _ _
  · exfalso; omega

/-- **The compact verifier accepts the honest compact proof** whenever the bincode verifier
accepts the honest batch of one shard without messages. -/
theorem verifyCompactBytesOf_honest (P : Profile) (hma : P.multiArity = true)
    (G : DomainSep.KeyedInput → Digest) {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hrank : rankOk sys = true) (T : FixedTrace Goldilocks)
    (hT : fixedTraceOk sys T = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (bw : BatchWitness Goldilocks) (hsz : bw.shards.size = 1) (hmsg : bw.messages = #[])
    (hw : allShardsOk sys bw = true) (hpcs : allPcsShapeOkU sys bw = true)
    (hcomp : allCompactOk sys bw = true) (hwire : honestWireOk sys bw = true)
    (hcw : claimsWireOkB (witnessClaims bw) = true) (grind : ChallengerState → ℕ → Goldilocks)
    (hacc : P.verifyBytesOf G vkBytes (encodeClaims (witnessClaims bw))
      (encodeMessages bw.messages) (encodeBatch (honestBytesBatchU P G key sys T bw grind)) =
        true) :
    P.verifyCompactBytesOf G vkBytes (encodeClaims (witnessClaims bw))
      (encodeCompactV6 (honestCompactU P G key sys T bw grind)) = true := by
  have hfit := compactFits_honestCompactU P hma G hs hrank T hT hiff bw hsz hw hpcs hcomp hwire
    grind
  have hb := honestBytesBatchU_eq_oneShardBatch P G key sys T bw grind hsz hmsg
  have hwok := wireOk_honestBytesBatchU P G key T bw grind hwire
  unfold Profile.verifyCompactBytesOf compactToBatchBytes
  rw [hk]
  simp only
  rw [decodeClaims_encodeClaims _ (claimsWireOk_of_claimsWireOkB hcw),
    decodeCompactV6_encodeCompactV6 hfit]
  simp only
  rw [← hb]
  simp only [hwok, ↓reduceIte]
  rw [← hmsg]
  exact hacc

/-! ## The final theorems -/

/-- **Completeness of the compact verifier read as a batch of one shard**, at a profile of one
shard without pinning, not hiding, folding by more than two and without commit proof of work: the
hypotheses of `verifyBytes_complete_final_oneShard_profile`, a batch without messages and the
compact check of the shards. The honest run fails with the same probability bound, and on every
transcript oracle on which it succeeds `verifyCompactBytesOf` under `mix GM GT` accepts the compact
encoding of the honest proof with the encoded claims of the witness. -/
theorem verifyCompactBytes_complete_final_oneShard_profile {P : Profile}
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
    (hcomp : allCompactOk sys bw = true)
    (hcount : shardCountOk bw = true) (hmsg : bw.messages.isEmpty = true)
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
        P.verifyCompactBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeCompactV6 (honestCompactU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hmw : messagesWireOkB bw.messages = true := by
    rw [Array.isEmpty_iff.mp hmsg]; simp [messagesWireOkB]
  obtain ⟨hsz, hprob, hend⟩ := verifyBytes_complete_final_oneShard_profile hshards1 hzk hpin hma
    hcp hk hs hfri hfixed hrank hplainL hplainZ hwidth T hT bw hS hw hpcs hcount hmw hpre hadm
    hwire hcw hzeros hbal W hW1 hW GM hcommit
  refine ⟨hsz, hprob, fun GT hrun => ?_⟩
  have hma' : P.multiArity = true := by simp [Profile.multiArity, hma]
  exact verifyCompactBytesOf_honest P hma' (mix GM GT) hk hs hrank T hT
    (isNone_iff_of_commit starkModel sys T _ hcommit) bw hsz (Array.isEmpty_iff.mp hmsg) hw hpcs
    hcomp hwire hcw _ (hend GT hrun)

/-- **Completeness of the compact verifier read as a batch of one shard at `FriParams.compact400KBBalanced`**,
for every profile of one shard at those parameters, not hiding and without pinning: the cost of
the searches is `friSamples · 3 · rejE + powFail W 28`. -/
theorem verifyCompactBytes_complete_final_ep1Balanced_profile {P : Profile}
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
    (hcomp : allCompactOk sys bw = true)
    (hcount : shardCountOk bw = true) (hmsg : bw.messages.isEmpty = true)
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
        P.verifyCompactBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeCompactV6 (honestCompactU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyCompactBytes_complete_final_oneShard_profile hshards1 hzk hpin
    (by rw [hfriP]; decide) (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcomp hcount hmsg hpre hadm hwire hcw hzeros hbal W
    hW1 hW GM hcommit
  rw [hfriP] at h
  exact h

/-- **Completeness of the compact verifier read as a batch of one shard at `FriParams.ultraCompact400KBZk`**,
for every profile of one shard at those parameters, not hiding and without pinning: the cost of
the searches is `friSamples · 3 · rejE + powFail W 30`. -/
theorem verifyCompactBytes_complete_final_ep1UltraZk_profile {P : Profile}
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
    (hcomp : allCompactOk sys bw = true)
    (hcount : shardCountOk bw = true) (hmsg : bw.messages.isEmpty = true)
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
        P.verifyCompactBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeCompactV6 (honestCompactU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyCompactBytes_complete_final_oneShard_profile hshards1 hzk hpin
    (by rw [hfriP]; decide) (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcomp hcount hmsg hpre hadm hwire hcw hzeros hbal W
    hW1 hW GM hcommit
  rw [hfriP] at h
  exact h

/-- **Completeness of the compact verifier read as a batch of one shard at `FriParams.compact400KBFast`**,
for every profile of one shard at those parameters, not hiding and without pinning: the cost of
the searches is `friSamples · 3 · rejE + powFail W 24`. -/
theorem verifyCompactBytes_complete_final_ep1Fast_profile {P : Profile}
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
    (hcomp : allCompactOk sys bw = true)
    (hcount : shardCountOk bw = true) (hmsg : bw.messages.isEmpty = true)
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
        P.verifyCompactBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeCompactV6 (honestCompactU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have h := verifyCompactBytes_complete_final_oneShard_profile hshards1 hzk hpin
    (by rw [hfriP]; decide) (by rw [hfriP]; rfl) hk hs (by rw [hfriP]; exact hfri) hfixed hrank
    hplainL hplainZ hwidth T hT bw hS hw hpcs hcomp hcount hmsg hpre hadm hwire hcw hzeros hbal W
    hW1 hW GM hcommit
  rw [hfriP] at h
  exact h

end Cryptix.CertiFRI.P3.CompleteFinal
