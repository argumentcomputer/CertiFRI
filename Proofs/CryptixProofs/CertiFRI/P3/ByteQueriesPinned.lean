import Cryptix.CertiFRI.Stark.Pinned
import CryptixProofs.CertiFRI.P3.ByteQueries

/-!
# Query count of the pinned byte-level verifier

The pinned batch verifier (`Stark.verifyBatchPinned`, either arity) against a byte-level oracle
`G` is computed by an oracle computation with at most
`3 · extSampleQueries + H · byteShardQueries q` queries for a batch with `H` headers and `q`
queries of FRI (`qc_verifyBatchPinned`): the sample of `z₀`, the two lookup challenges, then
every shard, each costing what a shard of the unpinned verifier costs (the pinned opening claims
have at most four commitments, as the unpinned ones, `size_openingClaimsPinned`).

`pinnedBatchQueries q S = 2304 + S · (50721 + 6985 q)` bounds a batch of at most `S` shards
(`pinnedBatchQueries_eq`).
-/

namespace Cryptix.CertiFRI.P3.ByteQueries

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Stark
open Encoding ByteOracle Cryptix.CertiFRI.Fri

section Pinned

variable (sep : DomainSep)

/-- The hashes of a pinned batch of at most `S` shards, at most: the sample of `z₀`, the two
lookup challenges, then every shard. -/
def pinnedBatchQueries (numQueries S : ℕ) : ℕ :=
  3 * extSampleQueries + S * byteShardQueries numQueries

theorem pinnedBatchQueries_eq (q S : ℕ) :
    pinnedBatchQueries q S = 2304 + S * (50721 + 6985 * q) := by
  rw [pinnedBatchQueries, byteShardQueries_eq]
  simp only [extSampleQueries, ChallengerState.rejectionFuel]

theorem size_openingClaimsPinned (sys : System Goldilocks Digest) (proof : PProof)
    (zeta z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) :
    (openingClaimsPinned sys proof zeta z0 pins).size ≤ 4 := by
  unfold openingClaimsPinned
  split <;> simp

theorem length_claimShape_openingClaimsPinned (sys : System Goldilocks Digest) (proof : PProof)
    (zeta z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) :
    (claimShape (openingClaimsPinned sys proof zeta z0 pins)).length ≤ 4 := by
  unfold claimShape
  rw [List.length_map, Array.length_toList]
  exact size_openingClaimsPinned sys proof zeta z0 pins

theorem qc_checkAfterChallengesPinned (multiArity : Bool) (sys : System Goldilocks Digest)
    (proof : PProof) (s : ChallengerState) (beta gamma acc z0 : GoldilocksExt3)
    (pins : Array (Array GoldilocksExt3)) :
    BQC (fun G => checkAfterChallengesPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc z0 pins)
      (byteShardQueries sys.fri.numQueries) := by
  refine QueryComputable.bind' (qc_mainChallenges sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
          && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
        && (if multiArity then
              verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
                (openingClaimsPinned sys proof ch.zeta z0 pins) proof.openingProof
            else
              verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
                (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
                (openingClaimsPinned sys proof ch.zeta z0 pins) proof.openingProof)
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesPinned; rfl) le_rfl
  by_cases hz : (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
      && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))) = true
  · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
    have hlen := length_claimShape_openingClaimsPinned sys proof ch.zeta z0 pins
    cases multiArity
    · have hv := (qc_verifyFromTensor sep ch.state sys.fri
        (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))
        ((openingClaimsPinned sys proof ch.zeta z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys proof ch.zeta z0 pins))
        (claimValues (openingClaimsPinned sys proof ch.zeta z0 pins)) proof.openingProof hk
        hlen).map fun v =>
          (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
            && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
          && (widthsUniform (openingClaimsPinned sys proof ch.zeta z0 pins) && v)
          && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
      exact hv.congr fun _ => rfl
    · have hv := (qc_verifyFromTensorMultiArity sep ch.state sys.fri
        (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))
        ((openingClaimsPinned sys proof ch.zeta z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys proof ch.zeta z0 pins))
        (claimValues (openingClaimsPinned sys proof ch.zeta z0 pins)) proof.openingProof hk
        hlen).map fun v =>
          (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
            && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins)))
          && (widthsUniform (openingClaimsPinned sys proof ch.zeta z0 pins) && v)
          && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
      exact hv.congr fun _ => rfl
  · have hz' : (zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0
        && tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ch.zeta z0 pins))) =
        false := by
      simpa using hz
    refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    rw [hz', Bool.false_and, Bool.false_and]

theorem qc_shardOkPinned (multiArity : Bool) (sys : System Goldilocks Digest)
    (s : ChallengerState) (beta gamma z0 : GoldilocksExt3) (shard : ℕ)
    (header : ShardHeader Goldilocks Digest) (pins : Array (Array GoldilocksExt3))
    (proof : PProof) :
    BQC (fun G => shardOkPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma z0 shard header
        pins proof)
      (byteShardQueries sys.fri.numQueries) :=
  ((qc_checkAfterChallengesPinned sep multiArity sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2 z0 pins).map fun v =>
      shapeOk sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr fun _ => rfl

/-- **Query count of the pinned byte-level verifier**, for a batch with `H` headers:
`3 · extSampleQueries + H · byteShardQueries q`. -/
theorem qc_verifyBatchPinned (multiArity : Bool) (init : ChallengerState)
    (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    BQC (fun G => verifyBatchPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys pb)
      (3 * extSampleQueries +
        pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries) := by
  refine QueryComputable.bind' (qc_sampleExt sep
      ((batchFirstMessage sys pb.batch.preamble).foldl ChallengerState.observe3 init))
    (m := 2 * extSampleQueries +
      pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun z0 G =>
      ((pb.batch.preamble.headers.size != 0
          && pb.batch.preamble.headers.size == pb.batch.proofs.size)
          && pinsOk sys pb.batch.preamble pb.pinned) &&
        ((messagesAccumulator
            (lookupChallenges (challengerOf sep G)
              ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).1
            (lookupChallenges (challengerOf sep G)
              ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.1
            (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
            shardOkPinned multiArity (prunedMmcs (baseHasherOf sep G))
              (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.2
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).1
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.1
              z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
          && pb.batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).1
              (lookupChallenges (challengerOf sep G)
                ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
            == 0))
    (fun z0 => ?_) (fun G => by unfold verifyBatchPinned; rfl) (by omega)
  refine QueryComputable.bind' (qc_lookupChallenges sep
      ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2))
    (m := pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      ((pb.batch.preamble.headers.size != 0
          && pb.batch.preamble.headers.size == pb.batch.proofs.size)
          && pinsOk sys pb.batch.preamble pb.pinned) &&
        ((messagesAccumulator lc.1 lc.2.1
            (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
            shardOkPinned multiArity (prunedMmcs (baseHasherOf sep G))
              (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1
              z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
          && pb.batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
            == 0))
    (fun lc => ?_) (fun G => by dsimp only) le_rfl
  have hl := QueryComputable.listAll (Y := ByteAns) (m := byteShardQueries sys.fri.numQueries)
    (fun G (x : (ShardHeader Goldilocks Digest × PProof) × ℕ) =>
      shardOkPinned multiArity (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
        (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 z0.1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
    ((pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx)
    (fun x _ => qc_shardOkPinned sep multiArity sys lc.2.2 lc.1 lc.2.1 z0.1 x.2 x.1.1
      (pb.pinned.getD x.2 #[]) x.1.2)
  refine ((hl.map fun v =>
      ((pb.batch.preamble.headers.size != 0
          && pb.batch.preamble.headers.size == pb.batch.proofs.size)
          && pinsOk sys pb.batch.preamble pb.pinned) &&
        ((messagesAccumulator lc.1 lc.2.1
            (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 && v
          && pb.batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
            == 0)).congr fun _ => rfl).mono ?_
  rw [List.length_zipIdx, List.length_zip, Array.length_toList, Array.length_toList]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

end Pinned

end Cryptix.CertiFRI.P3.ByteQueries
