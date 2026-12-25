import CryptixProofs.CertiFRI.Exec.Stark.CompletenessUnpinned
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedComplete
import CryptixProofs.CertiFRI.P3.ByteLinkSoundness

/-!
# Completeness of the byte-level verifier without pinning

`verifyBytesOf_complete`: the byte-level verifier of a profile without stage-1 pinning, with keyed
BLAKE3 answered by an oracle `G` (`Profile.verifyBytesOf`, `P3/ByteLinkSoundness.lean`), accepts
the bytes of the batch proof of the honest prover (`honestBytesBatchU`), with the encoded claims of
its shards and the encoded messages of the batch, for a key generated from the fixed traces `T`.
`verifyBytes_complete` is the same for the executable verifier `Profile.verifyBytes`, which is the
oracle verifier at `G = keyedDigest` (`Profile.verifyBytesOf_keyedDigest`).

The prover is the honest prover without pinning of `Exec/Stark/HonestProverUnpinned.lean` with
the honest polynomials of `Exec/Stark/HonestColumns.lean`, Plonky3's pruned Merkle proofs
(`HonestMmcs.pruned`), the challenger of the `v6` batch domain and the honest tensor-batched
opening prover (`tensorPcsProve`), folding with variable arity when the profile does
(`Profile.multiArity`). It is a mathematical function: no prover program is certified.

## Hypotheses

* On the key: it decodes to a system without pinning (`Key.toSystem`) with the profile's FRI
  parameters, generated from the fixed traces `T`; the runnable checks `rankOk`, `fixedTraceOk`,
  the sizes within the two-adicity, and the Prop checks `FixedOk`, plain zeros and lookups, one
  extension element per lookup group.
* On the witness: as in `verifyBatchTensorOf_complete` (`Exec/Stark/CompletenessUnpinned.lean`):
  shape checks (with `pcsShapeOkU`), degree check, zeros hold on the rows, all messages balanced.
* On the bytes: the profile's checks on the preamble and on the statement accept the honest
  preamble and statement (`Profile.preambleOk`, `statementAdmitted`), and the batch, the claims and
  the messages are representable on the wire.
* Failure events, at the challenges of the honest run under `G`: no vanishing lookup denominator
  (`BatchDenominatorsOk`), good out-of-domain points (`ShardPointsGoodU`).
* Proof of work: the witness search `grind` returns a passing witness in every state.

`verifyBytesOf_complete_except` separates the failure events (`ChallengesGoodU`) and bounds their
density over ideal challenges. The last section states that the pinned and the unpinned
completeness theorems cover profiles that fold with variable arity, such as those with the FRI
parameters `FriParams.compact400KBBalanced` (`Cryptix/CertiFRI/MultiArity.lean`).
-/

namespace Cryptix.CertiFRI.P3.Complete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle GoldilocksExt3

/-! ## The honest bytes -/

/-- **The honest batch proof without pinning under `G`**, for the profile `P`, the key `key` with
system `sys`, the fixed traces `T`, the batch witness `bw` and the witness search `grind`. -/
noncomputable def honestBytesBatchU (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) : Batch :=
  honestBatch starkModel sys T (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
    bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)

/-! ## The theorem -/

/-- **Completeness of the byte-level verifier without pinning under an oracle `G`.** For a key
that decodes to a system without pinning with the profile's FRI parameters and is generated from
the fixed traces `T`, and a batch witness that satisfies the statement (shape and degree checks,
zeros on every row, balanced messages), the byte-level verifier with keyed BLAKE3 answered by `G`
accepts the encoded honest proof with the encoded claims of its shards and messages of the batch,
unless a failure event happens at the challenges of the honest run (`hden`, `hgood`), given that
the witness search succeeds (`hgrind`). -/
theorem verifyBytesOf_complete (P : Profile) (G : DomainSep.KeyedInput → Digest)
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
    (hgrind : ∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) :
    P.verifyBytesOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatchU P G key sys T bw grind)))
      (encodeMessages bw.messages) (encodeBatch (honestBytesBatchU P G key sys T bw grind)) =
      true := by
  have hacc := verifyBatchTensorOf_complete starkModel sys T P.multiArity
    (prunedMmcs (baseHasherOf .v6Batch G)) (prunedMmcs (ext3HasherOf .v6Batch G))
    (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
    (tensorPcsProver starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind
      PinnedWalk.goldilocksExt3_toModel_injective (challengerOf_sampleBits_lt _ _) hgrind)
    indepOver_fp3 hfixed hrank hT hcommit htwo hplain hwidth bw
    (v6BatchInit key) hS hw hpcs hfit hzeros hbal hden hgood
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

/-- **Completeness of the executable byte-level verifier without pinning**
`Profile.verifyBytes`: `verifyBytesOf_complete` at the oracle `keyedDigest`, keyed BLAKE3 itself. -/
theorem verifyBytes_complete (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false)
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
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hpre : P.preambleOk sys (honestBytesBatchU P Encoding.keyedDigest key sys T bw grind) = true)
    (hadm : P.statementAdmitted sys
      (batchClaims (honestBytesBatchU P Encoding.keyedDigest key sys T bw grind))
      bw.messages = true)
    (hwire : (honestBytesBatchU P Encoding.keyedDigest key sys T bw grind).wireOk = true)
    (hcw : ClaimsWireOk
      (batchClaims (honestBytesBatchU P Encoding.keyedDigest key sys T bw grind)))
    (hmw : MessagesWireOk bw.messages)
    (hden : BatchDenominatorsOk starkModel sys T bw
      (starkModel.ext.toModel (honestLookupU starkModel sys
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1)
      (starkModel.ext.toModel (honestLookupU starkModel sys
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU starkModel sys (bw.shardAt h)
      (starkModel.ext.toModel (honestZetaU starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch Encoding.keyedDigest))
        (challengerOf .v6Batch Encoding.keyedDigest)
        (tensorPcsProve starkModel P.multiArity
          (HonestMmcs.pruned (baseHasherOf .v6Batch Encoding.keyedDigest))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch Encoding.keyedDigest))
          (challengerOf .v6Batch Encoding.keyedDigest) grind)
        bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h)))
    (hgrind : ∀ s bits, ((challengerOf .v6Batch Encoding.keyedDigest).checkWitness s bits
      (grind s bits)).1 = true) :
    P.verifyBytes vkBytes
      (encodeClaims (batchClaims (honestBytesBatchU P Encoding.keyedDigest key sys T bw grind)))
      (encodeMessages bw.messages)
      (encodeBatch (honestBytesBatchU P Encoding.keyedDigest key sys T bw grind)) = true := by
  rw [← Profile.verifyBytesOf_keyedDigest]
  exact verifyBytesOf_complete P Encoding.keyedDigest hk hs hfri hzk T bw grind hfixed
    hrank hT hcommit htwo hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hden
    hgood hgrind

/-! ## The failure events and their probability -/

/-- **The challenges of the honest run without pinning under `G`** that completeness depends on:
the lookup challenges and the out-of-domain point of every shard, in the model. The pinning point
of the tuple, unused without pinning, is zero. -/
noncomputable def honestChallengeTupleU (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks) :
    CompletenessChallenges Fp3Model bw.shards.size where
  z0 := 0
  beta := starkModel.ext.toModel (honestLookupU starkModel sys
    (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1
  gamma := starkModel.ext.toModel (honestLookupU starkModel sys
    (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).2.1
  zeta h := starkModel.ext.toModel (honestZetaU starkModel sys T
    (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
    bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h)

/-- **Completeness without pinning except on failure events, with their probability.** Under the
hypotheses of `verifyBytesOf_complete` other than the failure events, (1) for every oracle `G`
whose honest run has good challenges (`ChallengesGoodU`), the byte-level verifier accepts the
encoded honest proof, and (2) among challenge tuples drawn uniformly at random, the fraction that
are not good is at most `(|items| + Σ_h pointBadCount lb ks_h) / p ^ 3`. -/
theorem verifyBytesOf_complete_except (P : Profile)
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
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages) :
    (∀ G : DomainSep.KeyedInput → Digest,
      sys.preprocessedCommit = (if fixedCircuits sys = [] then none
        else some (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T))) →
      P.preambleOk sys (honestBytesBatchU P G key sys T bw grind) = true →
      P.statementAdmitted sys (batchClaims (honestBytesBatchU P G key sys T bw grind))
        bw.messages = true →
      (honestBytesBatchU P G key sys T bw grind).wireOk = true →
      ClaimsWireOk (batchClaims (honestBytesBatchU P G key sys T bw grind)) →
      (∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) →
      ChallengesGoodU starkModel sys T bw (honestChallengeTupleU P G key sys T bw grind) →
      P.verifyBytesOf G vkBytes
        (encodeClaims (batchClaims (honestBytesBatchU P G key sys T bw grind)))
        (encodeMessages bw.messages) (encodeBatch (honestBytesBatchU P G key sys T bw grind))
        = true) ∧
    Oracle.FractionLE (fun c : CompletenessChallenges Fp3Model bw.shards.size =>
        ¬ ChallengesGoodU starkModel sys T bw c)
      ((((honestBatchItems starkModel sys T bw).map Prod.snd).length
          + ∑ h : Fin bw.shards.size,
              pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d)
            : ℕ) / Fintype.card Fp3Model) := by
  refine ⟨fun G hcommit hpre hadm hwire hcw hgrind hgood =>
    verifyBytesOf_complete P G hk hs hfri hzk T bw grind hfixed hrank hT hcommit htwo
      hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hgood.1
      (fun h hh => hgood.2 ⟨h, hh⟩) hgrind, ?_⟩
  refine fractionLE_not_challengesGoodU starkModel sys T bw fun h hh => ?_
  have hp := hpcs h hh
  simp only [pcsShapeOkU, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.2

/-! ## Profiles with variable-arity folding -/

/-- A profile with the FRI parameters `FriParams.compact400KBBalanced` (folding arity up to
eight) folds with variable arity. -/
theorem multiArity_of_compact400KBBalanced {P : Profile}
    (hP : P.fri = FriParams.compact400KBBalanced) : P.multiArity = true := by
  unfold Profile.multiArity
  rw [hP]
  decide

/-- **Completeness without pinning for a variable-arity profile.** For a profile with the FRI
parameters `FriParams.compact400KBBalanced`, the byte-level verifier checks the opening proofs
with variable-arity folding (`Profile.multiArity`), and, under the hypotheses of
`verifyBytesOf_complete`, accepts the encoded honest proof, whose opening proofs are those of the
honest variable-arity prover (`tensorPcsProve` with `multiArity = true`). -/
theorem verifyBytesOf_complete_compact400KBBalanced (P : Profile)
    (hP : P.fri = FriParams.compact400KBBalanced) (G : DomainSep.KeyedInput → Digest)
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
    (hgrind : ∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) :
    P.multiArity = true ∧
      P.verifyBytesOf G vkBytes
        (encodeClaims (batchClaims (honestBytesBatchU P G key sys T bw grind)))
        (encodeMessages bw.messages) (encodeBatch (honestBytesBatchU P G key sys T bw grind)) =
        true :=
  ⟨multiArity_of_compact400KBBalanced hP,
    verifyBytesOf_complete P G hk hs hfri hzk T bw grind hfixed hrank hT hcommit htwo hplain
      hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hden hgood hgrind⟩

/-- **Completeness under pinning for a variable-arity profile.** For a profile with the FRI
parameters `FriParams.compact400KBBalanced`, the pinned byte-level verifier checks the opening
proofs with variable-arity folding (`Profile.multiArity`), and, under the hypotheses of
`verifyBytesPinnedOf_complete`, accepts the encoded honest pinned proof, whose opening proofs are
those of the honest variable-arity prover (`tensorPcsProve` with `multiArity = true`). -/
theorem verifyBytesPinnedOf_complete_compact400KBBalanced (P : Profile)
    (hP : P.fri = FriParams.compact400KBBalanced) (G : DomainSep.KeyedInput → Digest)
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
    (hgrind : ∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) :
    P.multiArity = true ∧
      P.verifyBytesPinnedOf G vkBytes
        (encodeClaims (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
        (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch P G key sys T bw grind)) =
        true :=
  ⟨multiArity_of_compact400KBBalanced hP,
    verifyBytesPinnedOf_complete P G hk hs hfri hzk hpin T bw grind hfixed hrank hT hcommit htwo
      hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hden hgood hgrind⟩

end Cryptix.CertiFRI.P3.Complete
