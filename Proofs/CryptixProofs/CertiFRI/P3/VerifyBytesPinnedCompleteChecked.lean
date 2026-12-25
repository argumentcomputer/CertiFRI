import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedComplete
import CryptixProofs.CertiFRI.P3.KeyQuotientFits
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessKeyChecks

/-!
# Completeness for checked keys, without the degree hypothesis

The completeness theorems of `P3/VerifyBytesPinnedComplete.lean` take the quotient-fit check
`Circuit.quotientFitsOk` of every active circuit as a hypothesis. A key that decodes passes
`Key.check`, which includes the check on every trace height up to `2 ^ twoAdicity`
(`P3/KeyQuotientFits.lean`), and the trace heights of a witness that passes `shardWitnessOk` are
at most the system's `maxLogDegree ≤ twoAdicity`. So for decoded keys the hypothesis holds:

* `Key.check_of_decodeKey`, `quotientFitsOk_of_decodeKey`;
* `verifyBytesPinnedOf_complete_checked`, `verifyBytesPinned_complete_checked`: the completeness
  theorems with that hypothesis discharged.
-/

namespace Cryptix.CertiFRI.P3.Complete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle GoldilocksExt3

/-- A decoded key passes its checks. -/
theorem Key.check_of_decodeKey {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) : key.check = true := by
  unfold decodeKey at hk
  split at hk
  · split at hk
    · next h => cases hk; exact h
    · cases hk
  · cases hk

/-- **The quotient-fit check holds for every active circuit of a witness of a decoded key.** -/
theorem quotientFitsOk_of_decodeKey {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (bw : BatchWitness Goldilocks)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true) :
    ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) =
        true := by
  intro h hh p hp
  have hb : key.buildSystem (twoAdicity - key.params.logBlowup) = some sys := by
    unfold Key.toPinnedSystem at hs
    split at hs
    · exact hs
    · cases hs
  have hmax : sys.maxLogDegree = twoAdicity - key.params.logBlowup := by
    unfold Key.buildSystem at hb
    split_ifs at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨_, -, rfl⟩ := hb
    rfl
  have hwh := hw h hh
  obtain ⟨hk', -⟩ := shardWitnessOk_pos sys (bw.shardAt h) hwh hp
  have hci : p.1 < sys.circuits.size := by
    have hmem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    have hlt := lt_of_mem_activeIndices hmem
    simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq] at hwh
    rw [← hwh.1.1.1]
    exact hlt
  exact Key.quotientFitsOk_of_check (Key.check_of_decodeKey hk) hb hci
    (by rw [hmax] at hk'; omega)

/-- **Completeness of the pinned byte-level verifier under an oracle `G`, for a decoded key**:
`verifyBytesPinnedOf_complete` with the quotient-fit hypothesis discharged by `Key.check`. -/
theorem verifyBytesPinnedOf_complete_checked (P : Profile) (G : DomainSep.KeyedInput → Digest)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hpre : P.pinnedPreambleChecks sys (honestBytesBatch P G key sys T bw grind).batch = true)
    (hadm : P.statementAdmitted sys (batchClaims (honestBytesBatch P G key sys T bw grind).batch)
      bw.messages = true)
    (hwire : (honestBytesBatch P G key sys T bw grind).wireOk = true)
    (hcw : ClaimsWireOk (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
    (hmw : MessagesWireOk bw.messages)
    (hden : BatchDenominatorsOk starkModel sys T bw
      (starkModel.ext.toModel (honestLookup starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
        (v6BatchInit key)).1)
      (starkModel.ext.toModel (honestLookup starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
        (v6BatchInit key)).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGood starkModel sys (bw.shardAt h)
      (starkModel.ext.toModel (honestZeta starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G)
        (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
        bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h))
      (starkModel.ext.toModel (honestZ0 starkModel sys (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
        (v6BatchInit key)).1))
    (hgrind : ∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) :
    P.verifyBytesPinnedOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
      (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch P G key sys T bw grind)) =
      true := by
  exact verifyBytesPinnedOf_complete P G hk hs hfri hzk hpin T bw grind hfixed hrank hT hcommit htwo
    hplain hwidth hS hw hpcs (quotientFitsOk_of_decodeKey hk hs bw hw) hzeros hbal hpre hadm
    hwire hcw hmw hden hgood hgrind


/-- **Completeness of the executable pinned byte-level verifier for a decoded key**: the
quotient-fit hypothesis discharged by `Key.check`. -/
theorem verifyBytesPinned_complete_checked (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest)
        (fixedMatsF starkModel sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hpre : P.pinnedPreambleChecks sys
      (honestBytesBatch P Encoding.keyedDigest key sys T bw grind).batch = true)
    (hadm : P.statementAdmitted sys
      (batchClaims (honestBytesBatch P Encoding.keyedDigest key sys T bw grind).batch)
      bw.messages = true)
    (hwire : (honestBytesBatch P Encoding.keyedDigest key sys T bw grind).wireOk = true)
    (hcw : ClaimsWireOk
      (batchClaims (honestBytesBatch P Encoding.keyedDigest key sys T bw grind).batch))
    (hmw : MessagesWireOk bw.messages)
    (hden : BatchDenominatorsOk starkModel sys T bw
      (starkModel.ext.toModel (honestLookup starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1)
      (starkModel.ext.toModel (honestLookup starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGood starkModel sys (bw.shardAt h)
      (starkModel.ext.toModel (honestZeta starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest)
        (tensorPcsProve starkModel P.multiArity
          (HonestMmcs.pruned (baseHasherOf .v6Batch Encoding.keyedDigest))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch Encoding.keyedDigest))
          (challengerOf .v6Batch Encoding.keyedDigest) grind)
        bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h))
      (starkModel.ext.toModel (honestZ0 starkModel sys
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1))
    (hgrind : ∀ s bits, ((challengerOf .v6Batch Encoding.keyedDigest).checkWitness s bits
      (grind s bits)).1 = true) :
    P.verifyBytesPinned vkBytes
      (encodeClaims (batchClaims (honestBytesBatch P Encoding.keyedDigest key sys T bw grind).batch))
      (encodeMessages bw.messages)
      (encodeBatchPinned (honestBytesBatch P Encoding.keyedDigest key sys T bw grind)) = true := by
  rw [← Profile.verifyBytesPinnedOf_keyedDigest]
  exact verifyBytesPinnedOf_complete_checked P Encoding.keyedDigest hk hs hfri hzk hpin T bw grind
    hfixed
    hrank hT hcommit htwo hplain hwidth hS hw hpcs hzeros hbal hpre hadm hwire hcw hmw hden
    hgood hgrind


/-- **Completeness of the pinned byte-level verifier under an oracle `G`, for a decoded key, with
runnable key checks**: `verifyBytesPinnedOf_complete_checked` with `System.FixedOk`, plain zeros and
lookups and the width of the lookup trace given by `Admissible.fixedOk`,
`Admissible.lookupsPlainOk`, `Admissible.constraintsPlainOk` and `stage2WidthOk 3`. -/
theorem verifyBytesPinnedOf_complete_bool (P : Profile) (G : DomainSep.KeyedInput → Digest)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : Stark.Admissible.fixedOk sys = true) (hrank : rankOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplainL : Stark.Admissible.lookupsPlainOk sys = true)
    (hplainZ : Stark.Admissible.constraintsPlainOk sys = true)
    (hwidth : stage2WidthOk 3 sys = true)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hpre : P.pinnedPreambleChecks sys (honestBytesBatch P G key sys T bw grind).batch = true)
    (hadm : P.statementAdmitted sys (batchClaims (honestBytesBatch P G key sys T bw grind).batch)
      bw.messages = true)
    (hwire : (honestBytesBatch P G key sys T bw grind).wireOk = true)
    (hcw : ClaimsWireOk (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
    (hmw : MessagesWireOk bw.messages)
    (hden : BatchDenominatorsOk starkModel sys T bw
      (starkModel.ext.toModel (honestLookup starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
        (v6BatchInit key)).1)
      (starkModel.ext.toModel (honestLookup starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
        (v6BatchInit key)).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGood starkModel sys (bw.shardAt h)
      (starkModel.ext.toModel (honestZeta starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G)
        (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
        bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h))
      (starkModel.ext.toModel (honestZ0 starkModel sys (Merkle.root (baseHasherOf .v6Batch G))
        (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
        (v6BatchInit key)).1))
    (hgrind : ∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) :
    P.verifyBytesPinnedOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
      (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch P G key sys T bw grind)) =
      true := by
  exact verifyBytesPinnedOf_complete_checked P G hk hs hfri hzk hpin T bw grind
    (Stark.Admissible.fixedOk_spec hfixed) hrank hT hcommit htwo
    (fun c hc => ⟨lookupsPlain_of_check hplainL c hc, zerosPlain_of_check hplainZ c hc⟩)
    (stage2Width_of_check hwidth) hS hw hpcs hzeros hbal hpre hadm hwire hcw hmw hden hgood hgrind

end Cryptix.CertiFRI.P3.Complete
