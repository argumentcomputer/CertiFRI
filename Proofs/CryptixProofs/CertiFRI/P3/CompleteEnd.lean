import CryptixProofs.CertiFRI.P3.HonestRunIdeal
import CryptixProofs.CertiFRI.P3.VerifyBytesCompletePow

/-!
# Completeness of the byte-level verifiers, end to end

For every Merkle oracle `GM`, over the lazily sampled transcript oracle `GT`:

* the challenge part of the honest run (`honestRunC`, `honestRunUC`) returns `false` with
  probability at most `idealPinned` (resp. `idealUnpinned`) plus `collisionBound (runQueries S)`
  (`HonestRunIdeal.honestRunC_ideal`, `HonestRunBound.prob_false_le`);
* on every `GT` where it returns `true`, the verifier under `mix GM GT` accepts the encoded honest
  proof, given the checks on that proof and that the proof-of-work witnesses of the honest run
  pass (`HonestPowOk`, `HonestPowOkU`), for any witness search.
-/

namespace Cryptix.CertiFRI.P3.HonestRunBound

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC GoldilocksExt3

/-- **Completeness of the pinned byte-level verifier, end to end.** -/
theorem verifyBytesPinned_complete_end (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages)
    (hcount : shardCountOk bw = true) (GM : DomainSep.KeyedInput → Digest) :
    prob (fun b _ => b = false) (honestRunC sys T key bw GM) [] ≤
        idealPinned sys T bw + collisionBound (runQueries bw.shards.size) ∧
      ∀ GT : DomainSep.KeyedInput → Digest, (honestRunC sys T key bw GM).run GT = true →
        sys.preprocessedCommit = (if fixedCircuits sys = [] then none
          else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T))) →
        P.pinnedPreambleChecks sys (honestBytesBatch P (mix GM GT) key sys T bw grind).batch = true →
        P.statementAdmitted sys
          (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw grind).batch)
          bw.messages = true →
        (honestBytesBatch P (mix GM GT) key sys T bw grind).wireOk = true →
        ClaimsWireOk (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw grind).batch) →
        HonestPowOk P (mix GM GT) key sys T bw grind →
        P.verifyBytesPinnedOf (mix GM GT) vkBytes
          (encodeClaims (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw grind).batch))
          (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) key sys T bw grind)) = true := by
  refine ⟨prob_false_le (queryBound_honestRunC sys T key bw GM)
    (HonestRunIdeal.honestRunC_ideal sys T key bw GM hpcs hcount),
    fun GT hrun hcommit hpre hadm hwire hcw hpow => ?_⟩
  have hcommit' : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch (mix GM GT)) (fixedMatsF starkModel sys T))) := by
    rw [baseHasherOf_mix]
    exact hcommit
  have hgood : ChallengesGood starkModel sys T bw
      (honestChallengeTuple P (mix GM GT) key sys T bw grind) :=
    (run_honestRunC sys T key bw GM GT P grind).mp hrun
  exact verifyBytesPinnedOf_complete_pow P (mix GM GT) hk hs hfri hzk hpin T bw grind hfixed hrank hT
    hcommit' htwo hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hgood.1
    (fun h hh => hgood.2 ⟨h, hh⟩) hpow

/-- **Completeness of the byte-level verifier without pinning, end to end**, the counterpart of
`verifyBytesPinned_complete_end`. -/
theorem verifyBytes_complete_end (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages)
    (hcount : shardCountOk bw = true) (GM : DomainSep.KeyedInput → Digest) :
    prob (fun b _ => b = false) (honestRunUC sys T key bw GM) [] ≤
        idealUnpinned sys T bw + collisionBound (runQueries bw.shards.size) ∧
      ∀ GT : DomainSep.KeyedInput → Digest, (honestRunUC sys T key bw GM).run GT = true →
        sys.preprocessedCommit = (if fixedCircuits sys = [] then none
          else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T))) →
        P.preambleOk sys (honestBytesBatchU P (mix GM GT) key sys T bw grind) = true →
        P.statementAdmitted sys (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw grind))
          bw.messages = true →
        (honestBytesBatchU P (mix GM GT) key sys T bw grind).wireOk = true →
        ClaimsWireOk (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw grind)) →
        HonestPowOkU P (mix GM GT) key sys T bw grind →
        P.verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw grind)))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw grind)) = true := by
  refine ⟨prob_false_le (queryBound_honestRunUC sys T key bw GM)
    (HonestRunIdeal.honestRunUC_ideal sys T key bw GM hpcs hcount),
    fun GT hrun hcommit hpre hadm hwire hcw hpow => ?_⟩
  have hcommit' : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch (mix GM GT)) (fixedMatsF starkModel sys T))) := by
    rw [baseHasherOf_mix]
    exact hcommit
  have hgood : ChallengesGoodU starkModel sys T bw
      (honestChallengeTupleU P (mix GM GT) key sys T bw grind) :=
    (run_honestRunUC sys T key bw GM GT P grind).mp hrun
  exact verifyBytesOf_complete_pow P (mix GM GT) hk hs hfri hzk T bw grind hfixed hrank hT
    hcommit' htwo hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hgood.1
    (fun h hh => hgood.2 ⟨h, hh⟩) hpow

end Cryptix.CertiFRI.P3.HonestRunBound
