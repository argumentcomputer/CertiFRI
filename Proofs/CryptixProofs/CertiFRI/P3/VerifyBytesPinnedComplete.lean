import CryptixProofs.CertiFRI.Exec.Stark.CompletenessProb
import CryptixProofs.CertiFRI.Exec.Stark.PcsHonest
import CryptixProofs.CertiFRI.P3.PrunedComplete
import CryptixProofs.CertiFRI.P3.BatchRoundTrip
import CryptixProofs.CertiFRI.P3.ByteLinkPinned
import CryptixProofs.CertiFRI.P3.PinnedWalkStep

/-!
# Completeness of the pinned byte-level verifier

`verifyBytesPinnedOf_complete`: the pinned byte-level verifier of a profile with keyed BLAKE3
answered by an oracle `G` (`Profile.verifyBytesPinnedOf`, `P3/ByteLinkPinned.lean`) accepts the
bytes of the batch proof of the honest prover (`honestBytesBatch`), with the encoded claims of its
shards and the encoded messages of the batch, for a key generated from the fixed traces `T`.
`verifyBytesPinned_complete` is the same for the executable verifier `Profile.verifyBytesPinned`,
which is the oracle verifier at `G = keyedDigest`.

The prover is the honest prover of `Exec/Stark/HonestProver.lean` with the honest polynomials of
`Exec/Stark/HonestColumns.lean`, Plonky3's pruned Merkle proofs (`HonestMmcs.pruned`), the
challenger of the `v6` batch domain and the honest tensor-batched opening prover
(`tensorPcsProve`). It is a mathematical function: no prover program is certified.

## Hypotheses

* On the key: it decodes to a pinned system with the profile's FRI parameters, generated from the
  fixed traces `T` (its fixed commitment is the root under `G` of their low-degree extensions);
  the runnable checks `rankOk`, `fixedTraceOk`, the sizes within the two-adicity, and the Prop
  checks `FixedOk`, plain zeros and lookups, one extension element per lookup group.
* On the witness: as in `verifyBatchPinned_complete` (`Exec/Stark/CompletenessBatch.lean`): shape
  checks, degree check, zeros hold on the rows, all messages balanced.
* On the bytes: the profile's checks on the preamble and on the statement accept the honest
  preamble and statement (`pinnedPreambleChecks`, `statementAdmitted`), and the batch, the claims
  and the messages are representable on the wire.
* Failure events, at the challenges of the honest run under `G`: no vanishing lookup denominator
  (`BatchDenominatorsOk`), good out-of-domain and pinning points (`ShardPointsGood`).
* Proof of work: the witness search `grind` returns a passing witness in every state.
-/

namespace Cryptix.CertiFRI.P3.Complete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle GoldilocksExt3

/-! ## The field model -/

/-- The coordinates of `Fp3Model` in the basis `(1, Y, Y ^ 2)` are independent over the base
field. -/
theorem indepOver_fp3 : starkModel.extData.IndepOver (baseField starkModel) := by
  intro a ha hsum k hk
  have hmem : ∀ k, ∃ b, a k = Fp3Model.embed b := by
    intro k
    obtain ⟨x, hx⟩ := ha k
    exact ⟨Goldilocks.toZMod x, hx.symm⟩
  obtain ⟨b0, h0⟩ := hmem 0
  obtain ⟨b1, h1⟩ := hmem 1
  obtain ⟨b2, h2⟩ := hmem 2
  change ∑ k ∈ Finset.range 3, a k * Fp3Model.basis k = 0 at hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2] at hsum
  have e : Fp3Model.embed b0 * Fp3Model.basis 0 + Fp3Model.embed b1 * Fp3Model.basis 1 +
      Fp3Model.embed b2 * Fp3Model.basis 2 = ⟨b0, b1, b2⟩ := by
    ext <;> simp [Fp3Model.basis, Fp3Model.embed, Fp3Model.xElem]
  rw [e] at hsum
  have hb := congrArg (fun y : Fp3Model => (y.c0, y.c1, y.c2)) hsum
  simp only [Prod.mk.injEq] at hb
  change k < 3 at hk
  interval_cases k
  · rw [h0, hb.1]; rfl
  · rw [h1, hb.2.1]; rfl
  · rw [h2, hb.2.2]; rfl

/-- The challenger samples integers in range. -/
theorem challengerOf_sampleBits_lt (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (s : ChallengerState) (bits : ℕ) : ((challengerOf sep G).sampleBits s bits).1 < 2 ^ bits :=
  Nat.mod_lt _ (Nat.two_pow_pos bits)

/-! ## The honest bytes -/

/-- **The honest batch proof under `G`**, for the profile `P`, the key `key` with system `sys`,
the fixed traces `T`, the batch witness `bw` and the witness search `grind`. -/
noncomputable def honestBytesBatch (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) : PinnedBatch :=
  honestPinnedBatch starkModel sys T (Merkle.root (baseHasherOf .v6Batch G))
    (challengerOf .v6Batch G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
    bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)

/-! ## The theorem -/

/-- **Completeness of the pinned byte-level verifier under an oracle `G`.** For a key that decodes
to a pinned system with the profile's FRI parameters and is generated from the fixed traces `T`,
and a batch witness that satisfies the statement (shape and degree checks, zeros on every row,
balanced messages), the pinned byte-level verifier with keyed BLAKE3 answered by `G` accepts the
encoded honest proof with the encoded claims of its shards and messages of the batch, unless a
failure event happens at the challenges of the honest run (`hden`, `hgood`), given that the
witness search succeeds (`hgrind`). -/
theorem verifyBytesPinnedOf_complete (P : Profile) (G : DomainSep.KeyedInput → Digest)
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
    P.verifyBytesPinnedOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
      (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch P G key sys T bw grind)) =
      true := by
  have hacc := verifyBatchPinned_complete starkModel sys T P.multiArity
    (prunedMmcs (baseHasherOf .v6Batch G)) (prunedMmcs (ext3HasherOf .v6Batch G))
    (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
    (tensorPcsProver starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind
      PinnedWalk.goldilocksExt3_toModel_injective (challengerOf_sampleBits_lt _ _) hgrind)
    PinnedWalk.goldilocksExt3_toModel_injective indepOver_fp3 hfixed hrank hT hcommit htwo hplain hwidth bw
    (v6BatchInit key) hS hw hpcs hfit hzeros hbal hden hgood
  unfold Profile.verifyBytesPinnedOf
  simp only [hzk, hpin, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk, hs,
    hfri, ne_eq, not_true_eq_false, decodeClaims_encodeClaims _ hcw,
    decodeMessages_encodeMessages _ hmw, decodeBatchPinned_encodeBatchPinned hwire,
    carriesStatement, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hpre, hacc⟩, trivial, rfl⟩, hadm⟩

/-- **Completeness of the executable pinned byte-level verifier** `Profile.verifyBytesPinned`:
`verifyBytesPinnedOf_complete` at the oracle `keyedDigest`, keyed BLAKE3 itself. -/
theorem verifyBytesPinned_complete (P : Profile)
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
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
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
  exact verifyBytesPinnedOf_complete P Encoding.keyedDigest hk hs hfri hzk hpin T bw grind hfixed
    hrank hT hcommit htwo hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hden
    hgood hgrind


/-! ## The failure events and their probability -/

/-- **The challenges of the honest run under `G`** that completeness depends on: the pinning
point, the lookup challenges and the out-of-domain point of every shard, in the model. -/
noncomputable def honestChallengeTuple (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks) :
    CompletenessChallenges Fp3Model bw.shards.size where
  z0 := starkModel.ext.toModel (honestZ0 starkModel sys (Merkle.root (baseHasherOf .v6Batch G))
    (challengerOf .v6Batch G) bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h))
    (v6BatchInit key)).1
  beta := starkModel.ext.toModel (honestLookup starkModel sys T
    (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1
  gamma := starkModel.ext.toModel (honestLookup starkModel sys T
    (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).2.1
  zeta h := starkModel.ext.toModel (honestZeta starkModel sys T
    (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G)
    (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
      (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
    bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h)

/-- **Completeness except on failure events, with their probability.** Under the hypotheses of
`verifyBytesPinnedOf_complete` other than the failure events, (1) for every oracle `G` whose
honest run has good challenges (`ChallengesGood`), the pinned byte-level verifier accepts the
encoded honest proof, and (2) among challenge tuples drawn uniformly at random, the fraction that
are not good is at most
`(pointBadCount lb ks₀ + |items| + Σ_h pointBadCount lb ks_h) / p ^ 3`. -/
theorem verifyBytesPinnedOf_complete_except (P : Profile)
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
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages) :
    (∀ G : DomainSep.KeyedInput → Digest,
      sys.preprocessedCommit = (if fixedCircuits sys = [] then none
        else some (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T))) →
      P.pinnedPreambleChecks sys (honestBytesBatch P G key sys T bw grind).batch = true →
      P.statementAdmitted sys (batchClaims (honestBytesBatch P G key sys T bw grind).batch)
        bw.messages = true →
      (honestBytesBatch P G key sys T bw grind).wireOk = true →
      ClaimsWireOk (batchClaims (honestBytesBatch P G key sys T bw grind).batch) →
      (∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) →
      ChallengesGood starkModel sys T bw (honestChallengeTuple P G key sys T bw grind) →
      P.verifyBytesPinnedOf G vkBytes
        (encodeClaims (batchClaims (honestBytesBatch P G key sys T bw grind).batch))
        (encodeMessages bw.messages) (encodeBatchPinned (honestBytesBatch P G key sys T bw grind))
        = true) ∧
    Oracle.FractionLE (fun c : CompletenessChallenges Fp3Model bw.shards.size =>
        ¬ ChallengesGood starkModel sys T bw c)
      ((pointBadCount sys.fri.logBlowup (batchKs sys bw starkModel.extData.d)
          + ((honestBatchItems starkModel sys T bw).map Prod.snd).length
          + ∑ h : Fin bw.shards.size,
              pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d)
            : ℕ) / Fintype.card Fp3Model) := by
  refine ⟨fun G hcommit hpre hadm hwire hcw hgrind hgood =>
    verifyBytesPinnedOf_complete P G hk hs hfri hzk hpin T bw grind hfixed hrank hT hcommit htwo
      hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hgood.1
      (fun h hh => hgood.2 ⟨h, hh⟩) hgrind, ?_⟩
  refine fractionLE_not_challengesGood starkModel sys T bw fun h hh => ?_
  have hp := hpcs h hh
  simp only [pcsShapeOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.2

/-- **The residual of the probabilistic statement**: that the challenge tuple of the honest run
under a uniformly random oracle `G` (`honestChallengeTuple`) is not good with probability at most
`ε`. In the lazily sampled random-oracle model of `Theory/Oracle/Prob.lean`: some oracle
computation with at most `N` queries computes, against every oracle, whether the tuple is good,
and returns `false` with probability at most `ε`.

`verifyBytesPinnedOf_complete_except` bounds by `ε` the fraction of bad tuples among uniform
tuples. Transferring this to the oracle needs the honest prover written as an oracle computation
(its Merkle commitments, which fix the transcript points of the challenges, are themselves
answers of `G`), the freshness of every transcript query of the honest run, and the distribution
of the challenger's rejection sampling of 64-bit words (`P3/ChallengerUniform.lean` bounds a single
sample; a sample that exhausts its fuel makes the verifier reject). -/
def HonestChallengesUniform (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) (N : ℕ) (ε : ℝ) : Prop :=
  ∃ c : Oracle.OracleComp ByteAns Bool, c.QueryBound N ∧
    (∀ G, c.run G = true ↔
      ChallengesGood starkModel sys T bw (honestChallengeTuple P G key sys T bw grind)) ∧
    Oracle.OracleComp.prob (fun b _ => b = false) c [] ≤ ε

end Cryptix.CertiFRI.P3.Complete
