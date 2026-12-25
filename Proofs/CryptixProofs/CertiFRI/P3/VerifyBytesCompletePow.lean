import CryptixProofs.CertiFRI.P3.VerifyBytesComplete

/-!
# Completeness with the proof of work as an event of the honest run

The completeness theorems of `VerifyBytesPinnedComplete.lean` and `VerifyBytesComplete.lean` take a
witness search that passes in every state (`hgrind`). Here the opening prover is
`tensorPcsProverPow`, complete for any search at every call where the proof-of-work witnesses of
its own run pass. The hypothesis is then only about the states the honest run reaches:

* `HonestPowOk` (pinned) and `HonestPowOkU` (unpinned): at the opening call of every shard of the
  honest run, the proof-of-work witnesses of the honest opening proof pass their checks;
* `verifyBytesPinnedOf_complete_pow`, `verifyBytesOf_complete_pow`: the byte-level verifiers
  accept the encoded honest proof under these events, for any witness search `grind`.
-/

namespace Cryptix.CertiFRI.P3.Complete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle GoldilocksExt3

/-- The honest opening prover under `G` with the witness search `grind`, complete where its own
proof-of-work witnesses pass. -/
noncomputable def powProver (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (grind : ChallengerState → ℕ → Goldilocks) :
    PcsProver starkModel (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (pinnedPcsCheck P.multiArity (prunedMmcs (baseHasherOf .v6Batch G))
        (prunedMmcs (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G)) :=
  tensorPcsProverPow starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
    (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind
    PinnedWalk.goldilocksExt3_toModel_injective (challengerOf_sampleBits_lt _ _)

/-- **The proof of work of the pinned honest run passes**: at the opening call of every shard,
the witnesses of the honest opening proof pass their checks. -/
def HonestPowOk (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) : Prop :=
  ∀ h < bw.shards.size, ShardPre starkModel sys T (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
    (challengerOf .v6Batch G) (powProver P G grind) (bw.shardAt h)
    (honestShardPolys starkModel sys T (bw.shardAt h))
    (honestLookup starkModel sys T (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).2.2
    (honestLookup starkModel sys T (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).1
    (honestLookup starkModel sys T (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).2.1
    (honestZ0 starkModel sys (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).1 h

/-- **The proof of work of the unpinned honest run passes.** -/
def HonestPowOkU (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) : Prop :=
  ∀ h < bw.shards.size, ShardPreU starkModel sys T
    (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
    (challengerOf .v6Batch G) (powProver P G grind) (bw.shardAt h)
    (honestShardPolys starkModel sys T (bw.shardAt h))
    (honestLookupU starkModel sys (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).2.2
    (honestLookupU starkModel sys (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).1
    (honestLookupU starkModel sys (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
      (v6BatchInit key)).2.1 h

/-- **Completeness of the pinned byte-level verifier with the proof of work as an event**: the
hypotheses of `verifyBytesPinnedOf_complete`, with `HonestPowOk` in place of a search that passes
in every state. -/
theorem verifyBytesPinnedOf_complete_pow (P : Profile) (G : DomainSep.KeyedInput → Digest)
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
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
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
    (hpow : HonestPowOk P G key sys T bw grind) :
    P.verifyBytesPinnedOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
      (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch P G key sys T bw grind)) =
      true := by
  have hacc := verifyBatchPinned_complete starkModel sys T P.multiArity
    (prunedMmcs (baseHasherOf .v6Batch G)) (prunedMmcs (ext3HasherOf .v6Batch G))
    (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
    (powProver P G grind)
    PinnedWalk.goldilocksExt3_toModel_injective indepOver_fp3 hfixed hrank hT hcommit htwo hplain hwidth bw
    (v6BatchInit key) hS hw hpcs hfit hzeros hbal hden hgood hpow
  unfold Profile.verifyBytesPinnedOf
  simp only [hzk, hpin, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk, hs,
    hfri, ne_eq, not_true_eq_false, decodeClaims_encodeClaims _ hcw,
    decodeMessages_encodeMessages _ hmw, decodeBatchPinned_encodeBatchPinned hwire,
    carriesStatement, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hpre, hacc⟩, trivial, rfl⟩, hadm⟩

/-- **Completeness of the byte-level verifier without pinning with the proof of work as an
event**: the hypotheses of `verifyBytesOf_complete`, with `HonestPowOkU` in place of a search that
passes in every state. -/
theorem verifyBytesOf_complete_pow (P : Profile) (G : DomainSep.KeyedInput → Digest)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false)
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
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hpre : P.preambleOk sys (honestBytesBatchU P G key sys T bw grind) = true)
    (hadm : P.statementAdmitted sys (batchClaims (honestBytesBatchU P G key sys T bw grind))
      bw.messages = true)
    (hwire : (honestBytesBatchU P G key sys T bw grind).wireOk = true)
    (hcw : ClaimsWireOk (batchClaims (honestBytesBatchU P G key sys T bw grind)))
    (hmw : MessagesWireOk bw.messages)
    (hden : BatchDenominatorsOk starkModel sys T bw
      (starkModel.ext.toModel (honestLookupU starkModel sys
        (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1)
      (starkModel.ext.toModel (honestLookupU starkModel sys
        (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU starkModel sys (bw.shardAt h)
      (starkModel.ext.toModel (honestZetaU starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G)
        (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
        bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h)))
    (hpow : HonestPowOkU P G key sys T bw grind) :
    P.verifyBytesOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatchU P G key sys T bw grind)))
      (encodeMessages bw.messages) (encodeBatch (honestBytesBatchU P G key sys T bw grind)) =
      true := by
  have hacc := verifyBatchTensorOf_complete starkModel sys T P.multiArity
    (prunedMmcs (baseHasherOf .v6Batch G)) (prunedMmcs (ext3HasherOf .v6Batch G))
    (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
    (powProver P G grind)
    indepOver_fp3 hfixed hrank hT hcommit htwo hplain hwidth bw
    (v6BatchInit key) hS hw hpcs hfit hzeros hbal hden hgood hpow
  have hacc' : (if P.multiArity then
        verifyBatchMultiArityOf .v6Batch G (v6BatchInit key) sys
          (honestBytesBatchU P G key sys T bw grind)
      else verifyBatchOf .v6Batch G (v6BatchInit key) sys
          (honestBytesBatchU P G key sys T bw grind)) = true := hacc
  unfold Profile.verifyBytesOf
  simp only [hzk, Bool.false_eq_true, ↓reduceIte, hk, hs, hfri, ne_eq, not_true_eq_false,
    decodeClaims_encodeClaims _ hcw, decodeMessages_encodeMessages _ hmw,
    decodeBatch_encodeBatch hwire, carriesStatement, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hpre, hacc'⟩, trivial, rfl⟩, hadm⟩

end Cryptix.CertiFRI.P3.Complete
