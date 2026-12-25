import CryptixProofs.CertiFRI.Exec.Stark.HonestProver

/-!
# An honest prover for the batch STARK without pinning

This file defines, as a mathematical function, the batch proof that an honest prover sends to the
batch verifier without stage-1 pinning (`honestBatch`, checked by `verifyBatchTensor` and
`verifyBatchTensorMultiArity`, `Cryptix/CertiFRI/Stark/Verifier.lean`), for a key whose fixed traces are
`T`. Nothing here is a program: values of the model field `K` are sent as chosen representatives,
and no prover implementation is certified.

The prover is that of `Exec/Stark/HonestProver.lean` without the pinning step: the polynomials
(`ShardPolys`) and the opening prover are inputs, the matrices, the commitments and the opened
rows are those of `shardSkeleton`, and the opening claims are `openingClaims` (points `ζ` and its
successor) instead of `openingClaimsPinned`.

## The run

1. The prover commits to the low-degree extensions of the main traces of each shard and publishes
   the headers; the preamble is the headers and the messages of the batch (`honestPreamble`).
2. It squeezes `β`, `γ` after `batchFirstMessage` (`honestLookupU`).
3. In every shard, from the shared state after absorbing the shard's position
   (`honestShardStateU`): it commits to the lookup traces, sends the lookup sums leaving the
   circuits, squeezes `α`, commits to the quotients, squeezes `ζ`, sends the values of the columns
   at `ζ` and at its successor, and proves the opening claims with the opening prover from the
   state after `ζ` (`honestShardProofUnpinned`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D) (chal : Challenger σ F EF D)

/-! ## The proof of one shard -/

/-- **The proof of one shard** without pinning, from the challenger state `s` after the shard's
position is absorbed, with the lookup challenges `β`, `γ` and the opening prover `prove`. -/
noncomputable def honestShardProofUnpinned {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (w : ShardWitness F) (P : ShardPolys K) (s : σ) (β γ : EF) : Proof F EF D IP CP :=
  let βK := M.ext.toModel β
  let γK := M.ext.toModel γ
  let acc := M.ext.toModel (claimsAccumulator β γ w.claims).2
  let stage2 := commitIn (stage2Mats M sys w P βK γK acc)
  let accs : Array EF :=
    ((activeIndices w.active).zipIdx.map fun p => rep M (P.accOut βK γK acc p.2)).toArray
  let a := chal.sampleExt (chal.observeAll s (.digest stage2 :: accs.toList.map .ext))
  let αK := M.ext.toModel a.1
  let quot := commitIn (quotientMats M sys w P βK γK acc αK)
  let z := chal.sampleExt (chal.observe a.2 (.digest quot))
  let zK := M.ext.toModel z.1
  shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot
    (prove z.2 sys.fri (shardCommitted M sys T w P βK γK acc αK)
      (openingClaims sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot emptyFriProof) z.1))

/-! ## The batch -/

/-- The lookup challenges `β`, `γ` of the honest run without pinning, with the state after them:
squeezed right after the preamble. -/
noncomputable def honestLookupU (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) :
    EF × EF × σ :=
  lookupChallenges chal
    (chal.observeAll init (batchFirstMessage sys (honestPreamble M sys commitIn bw P)))

/-- The state from which shard `h` of the honest run without pinning is checked: after `β`, `γ`
and the shard's position. -/
noncomputable def honestShardStateU (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ)
    (h : ℕ) : σ :=
  chal.observe (honestLookupU M sys commitIn chal bw P init).2.2 (observeNat h)

/-- The proof of shard `h` of the honest run without pinning. -/
noncomputable def honestShardU {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) (h : ℕ) : Proof F EF D IP CP :=
  honestShardProofUnpinned M sys T commitIn chal prove (bw.shardAt h) (P h)
    (honestShardStateU M sys commitIn chal bw P init h)
    (honestLookupU M sys commitIn chal bw P init).1
    (honestLookupU M sys commitIn chal bw P init).2.1

/-- The out-of-domain point of shard `h` of the honest run without pinning, as the verifier
derives it. -/
noncomputable def honestZetaU {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) (h : ℕ) : EF :=
  (mainChallenges chal (honestShardStateU M sys commitIn chal bw P init h)
    (honestShardU M sys T commitIn chal prove bw P init h)).zeta

/-- **The batch proof of the honest prover without pinning**, from the challenger state `init`,
for the batch witness `bw` with the polynomials `P h` of shard `h`, the commitment `commitIn` of
the input scheme and the opening prover `prove`. -/
noncomputable def honestBatch {IP CP : Type}
    (prove : σ → FriParams → Committed F K → Array (CommitmentOpening EF D) →
      FriProof F EF D IP CP)
    (bw : BatchWitness F) (P : ℕ → ShardPolys K) (init : σ) : BatchProof F EF D IP CP where
  preamble := honestPreamble M sys commitIn bw P
  proofs := Array.ofFn (n := bw.shards.size) fun h =>
    honestShardU M sys T commitIn chal prove bw P init h.val

end Cryptix.CertiFRI.Exec.Stark
