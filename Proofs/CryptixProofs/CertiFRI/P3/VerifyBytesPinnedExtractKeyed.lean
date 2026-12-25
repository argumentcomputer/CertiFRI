import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtractAll
import CryptixProofs.CertiFRI.P3.ByteLinkHybridLog
import CryptixProofs.CertiFRI.P3.PinnedWalkChals
import CryptixProofs.CertiFRI.P3.ExtractWords
import CryptixProofs.CertiFRI.P3.CommitOutputs

/-!
# Straight-line extraction for the pinned byte-level verifier with a generated key

Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces inside the
random-oracle experiment, with the byte-level extractor `extractBytes`
(`P3/VerifyBytesPinnedExtract.lean`), at the bound of
`verifyBytesPinned_soundness_v6_569_keyed_checked`, under the same hypotheses.

## The extractor

`extractBytes k₀ sys θ l d proofBytes` reads the final byte-level log `l` of the experiment (key
generation, the adversary, the check), the digest `d` of the generated key and the proof bytes:
the committed rows of the Merkle entries of `l`, the challenges `z₀`, `β`, `γ` of the log-strict
challenger, and, for every pair (shard, active circuit), a member of the Johnson ball selected by
the values pinned at `z₀` and by the constraints at `β`, `γ`.

## Proof

The transcript hybrid for events that read the byte-level log
(`ByteLinkHybrid.prob_byteExperiment_le_hybridLoss_log`) bounds the byte-level event by the
field-level event for the simulated adversary that also returns the byte-level log, in states the
simulator reaches with no bad entry in either log. There, against every field-level oracle `f`
that agrees with the final field-level log `L''` and accepts:

* the challenges read off the byte-level log are those of `f` (`byteChals_eq_pinnedChalsOf`);
* every commitment the proof opens, and the key's digest, are answers of byte-level Merkle
  entries: against the oracle that answers every query outside the log with a digest other than
  the commitment, the accepting checks hash to it (`commitOutputs_of_verifyBatchPinned`,
  `isHashOutput_root`). So they are digests of the field-level log `L` the simulated adversary
  leaves, and, without a joint hit in `L''`, the committed rows under them in `L''` are those of
  `L`, which are those of the byte-level Merkle entries (`ExtractWords`);
* so the candidates of every pair are the same on both sides, and every candidate family is a
  witness of the statement when the final field-level log is `GoodValid`
  (`knowledge_pinnedFixed_v6_569_all_sq`).

## Results

* `ExtractedValidBytes`: the extracted family witnesses the statement, and its stage-1 tuples are
  the only members of their stage-1 balls, under the committed rows of the byte-level log, that
  take the pinned values at the `z₀` read off it.
* `extractedValidBytes_of_goodValid`: the deterministic core.
* `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique`,
  `verifyBytesPinned_knowledge_v6_569_keyed_checked`: **knowledge soundness at the bound of
  `verifyBytesPinned_soundness_v6_569_keyed_checked`.**
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful PinnedWalk VerifyBytesPinnedKeyed IdealCoords TranscriptSim
  ExtractWords CommitOutputs PinnedWalkChals PinnedWalkFamily ChainCoupling
open Polynomial

/-! ## Validity of the extracted family -/

/-- **The byte-level extracted family is valid** for the log `l`, the key digest `d` and the
pinned batch `pb`: it witnesses the statement (`StatementWitness`), and its stage-1 tuples are the
only members of their stage-1 balls under the committed rows of the Merkle entries of `l` that
take the pinned values of `pb` at the `z₀` read off `l` (`StageOneUnique`). -/
def ExtractedValidBytes (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest) (pb : PinnedBatch) : Prop :=
  StatementWitness starkModel sys T B pb.batch.preamble
      (pinnedSelect starkModel (sys.withFixedCommit d)
        (starkModel.baseRows
          (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
        θ pb.batch.proofs pb.pinned (byteChals k₀ sys l d pb).1 (byteChals k₀ sys l d pb).2.1
        (byteChals k₀ sys l d pb).2.2 pb.batch.preamble) ∧
    StageOneUnique starkModel (sys.withFixedCommit d) θ
      (starkModel.baseRows
        (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
      pb.batch.preamble (starkModel.ext.toModel (byteChals k₀ sys l d pb).1)
      (batchPinVals starkModel pb.pinned)
      (pinnedSelect starkModel (sys.withFixedCommit d)
        (starkModel.baseRows
          (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
        θ pb.batch.proofs pb.pinned (byteChals k₀ sys l d pb).1 (byteChals k₀ sys l d pb).2.1
        (byteChals k₀ sys l d pb).2.2 pb.batch.preamble)

/-- The extracted family of `ExtractedValidBytes` is `extractBytes`. -/
theorem extractBytes_eq (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ) (l : Log ByteAns)
    (d : Digest) (proofBytes : ByteArray) :
    extractBytes k₀ sys θ l d proofBytes =
      pinnedSelect starkModel (sys.withFixedCommit d)
        (starkModel.baseRows
          (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
        θ (pinnedBatchOf proofBytes).batch.proofs (pinnedBatchOf proofBytes).pinned
        (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).1
        (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).2.1
        (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).2.2
        (pinnedBatchOf proofBytes).batch.preamble :=
  rfl

/-! ## Candidates under two logs -/

section Congr

variable {M : StarkModel Goldilocks GoldilocksExt3 Fp3Model} {sys : System Goldilocks Digest}
  {com com' : Compiled.Committed Fp3Model Digest} {θ : ℝ} {IP CP : Type}
  {proofs : Array (Proof Goldilocks GoldilocksExt3 Digest IP CP)}
  {pinned : Array (Array (Array GoldilocksExt3))} {z0 β γ : GoldilocksExt3}

/-- A candidate only reads the committed rows under the stage-1 and stage-2 commitments of its
shard and under the commitment to the fixed traces. -/
theorem pinnedCand_congr {q : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ)}
    (h1 : com q.2.1.stage1Commit = com' q.2.1.stage1Commit)
    (h2 : com (stage2Of proofs q.1) = com' (stage2Of proofs q.1))
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    (v : Fin (w12 (sys.circuits.getD q.2.2.1 default)) → Fp3Model[X]) :
    PinnedCand M sys com θ proofs pinned z0 β γ q v ↔
      PinnedCand M sys com' θ proofs pinned z0 β γ q v := by
  unfold PinnedCand
  rw [inBall_quot_congr (quot' := quotOf proofs q.1) h1 h2 h3]

end Congr

/-! ## The deterministic core -/

section Core

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

private theorem exists_ne_digest (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

/-- The oracle that answers the log and every other query with `v`. -/
private noncomputable def avoid (l : Log ByteAns) (v : Digest) : DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoid_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoid l v x = y :=
  fun x y h => by simp [avoid, h]

/-- **A digest the Merkle hasher of the avoiding oracle outputs is the answer of a byte-level Merkle
entry of the log.** -/
private theorem answer_of_isHashOutput {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Batch (avoid l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoid, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoid, hlx, Option.getD_some] at hx
    rw [hx]

/-- **The deterministic core.** In a state the transcript simulator of the family grammar reaches,
with a field-level log `L` that carries the coordinate log and holds no query without a coordinate
there, no bad entry in either log, a byte-level log on which the check accepts the attempt
`(d, pb)`, and a final field-level log `L''` extending `L` that is `GoodValid`: for every oracle
that agrees with `L''` and accepts, the byte-level extracted family is valid. -/
theorem extractedValidBytes_of_goodValid (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T false f (d, pb) = true)
    (hgood : GoodValid s₀ starkModel sys T θ P.bounds false L'' (d, pb)) :
    ExtractedValidBytes k₀ sys T P.bounds θ lb d pb := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hsz, hst1, hcand, hvalid⟩ := hall f hf hfacc
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hch : byteChals k₀ sys lb d pb = pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb :=
    byteChals_eq_pinnedChalsOf (T := T) hma hadm hpinOk hmainOk le_rfl s₀ hr hco hb hb' hacc f hfL
  have hlookL := spongeHashLookup_eq_merkleLogOf hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf hr hco hkeys
  -- the committed rows under a digest answered by a byte-level Merkle entry
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1)
      lb q r).mpr ⟨x, hq, hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  -- the commitments of the proofs and the key's digest are such digests
  have hcommit : ∀ k (hk : k < pb.batch.proofs.size),
      (∃ x, lb.dlookup x = some pb.batch.proofs[k].stage1Commit ∧
        ∃ q, merkleQ .v6Batch x = some q) ∧
      (∃ x, lb.dlookup x = some pb.batch.proofs[k].stage2Commit ∧
        ∃ q, merkleQ .v6Batch x = some q) := by
    intro k hk
    have hout : ∀ v,
        (IsHashOutput (baseHasherOf .v6Batch (avoid lb v)) pb.batch.proofs[k].stage1Commit ∧
          IsHashOutput (baseHasherOf .v6Batch (avoid lb v)) pb.batch.proofs[k].stage2Commit) := by
      intro v
      have hs : (P.pinnedPreambleChecks (sys.withFixedCommit d) pb.batch &&
          verifyBatchPinned P.multiArity (prunedMmcs (baseHasherOf .v6Batch (avoid lb v)))
            (prunedMmcs (ext3HasherOf .v6Batch (avoid lb v))) (strictLog .v6Batch lb)
            (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d) pb) = true :=
        hacc.2 (avoid lb v) (avoid_agrees lb v)
      rw [hma, Bool.and_eq_true] at hs
      obtain ⟨h₁, h₂, -⟩ := commitOutputs_of_verifyBatchPinned
        (H₁ := baseHasherOf .v6Batch (avoid lb v)) (H₂ := ext3HasherOf .v6Batch (avoid lb v))
        (sys := sys.withFixedCommit d) (pb := pb) hqn hs.2 hk
      exact ⟨h₁, h₂⟩
    obtain ⟨v₁, hv₁⟩ := exists_ne_digest pb.batch.proofs[k].stage1Commit
    obtain ⟨v₂, hv₂⟩ := exists_ne_digest pb.batch.proofs[k].stage2Commit
    exact ⟨answer_of_isHashOutput hv₁ (hout v₁).1,
      answer_of_isHashOutput hv₂ (hout v₂).2⟩
  have hkey : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digest d
    have h : Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch (avoid lb v))
        (fixedMatsF starkModel sys T) = d := hacc.1 (avoid lb v) (avoid_agrees lb v)
    refine answer_of_isHashOutput hv ?_
    rw [← h]
    exact isHashOutput_root _ _
  -- the candidates are the same under the two logs
  set comB := starkModel.baseRows
    (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) lb))
  set comL := starkModel.baseRows (spongeCommittedRow L'')
  have h3 : ∀ root, (sys.withFixedCommit d).preprocessedCommit = some root →
      comB root = comL root := by
    intro root hroot
    cases hroot
    exact baseRows_congr _ (hrows d hkey).symm
  have hpair : ∀ q ∈ shardPairs pb.batch.preamble,
      comB q.2.1.stage1Commit = comL q.2.1.stage1Commit ∧
        comB (stage2Of pb.batch.proofs q.1) = comL (stage2Of pb.batch.proofs q.1) := by
    intro q hq
    have hh := (mem_shardPairs_iff.mp hq).1
    have hk : q.1 < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
    have hp : pb.batch.proofs[q.1]? = some pb.batch.proofs[q.1] := Array.getElem?_eq_getElem hk
    rw [hst1 _ _ _ hh hp]
    have hs2 : stage2Of pb.batch.proofs q.1 = pb.batch.proofs[q.1].stage2Commit := by
      simp [stage2Of, hp]
    rw [hs2]
    exact ⟨baseRows_congr _ (hrows _ (hcommit _ hk).1).symm,
      baseRows_congr _ (hrows _ (hcommit _ hk).2).symm⟩
  have hiff : ∀ q ∈ shardPairs pb.batch.preamble, ∀ v,
      PinnedCand starkModel (sys.withFixedCommit d) comB θ pb.batch.proofs pb.pinned
          (byteChals k₀ sys lb d pb).1 (byteChals k₀ sys lb d pb).2.1
          (byteChals k₀ sys lb d pb).2.2 q v ↔
        PinnedCand starkModel (sys.withFixedCommit d) comL θ pb.batch.proofs pb.pinned
          (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).1
          (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.1
          (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.2 q v := by
    intro q hq v
    rw [hch]
    exact pinnedCand_congr (hpair q hq).1 (hpair q hq).2 h3 v
  have hw : ∀ q ∈ shardPairs pb.batch.preamble,
      PinnedCand starkModel (sys.withFixedCommit d) comL θ pb.batch.proofs pb.pinned
        (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).1
        (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.1
        (pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb).2.2 q
        (pinnedSelect starkModel (sys.withFixedCommit d) comB θ pb.batch.proofs pb.pinned
          (byteChals k₀ sys lb d pb).1 (byteChals k₀ sys lb d pb).2.1
          (byteChals k₀ sys lb d pb).2.2 pb.batch.preamble q.1 q.2.2) := by
    intro q hq
    obtain ⟨v, hv⟩ := hcand q hq
    exact (hiff q hq _).mp (pinnedSelect_spec hq ⟨v, (hiff q hq v).mpr hv⟩)
  obtain ⟨hW, hU⟩ := hvalid _ hw
  refine ⟨hW, fun q hq v hv hy => hU q hq v ?_ ?_⟩
  · exact (inBall1_congr (hpair q hq).1 h3).mp hv
  · intro i
    rw [← hch]
    exact hy i

end Core

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of the pinned byte-level verifier for keys generated from fixed traces,
with the stage-1 tuples determined by the byte-level log**, for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of commit-phase proof
of work and the statement checks on, under the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_checked`.

There is a computation of the byte-level check such that, for every byte-level adversary with at
most `Q` queries on the bytes of every key, outputting claims, messages and a proof: in the
experiment that generates the key from `T` by oracle queries, runs the adversary on its bytes and
then the check, the probability that `verifyBytesPinnedOf` accepts the generated key with the
adversary's output, against an oracle agreeing with the final log, while the family extracted from
the final byte-level log, the digest of the generated key and the proof (`ExtractedValidBytes`)
does not witness the statement of the decoded preamble, or its stage-1 tuples are not the only
pinned members of their stage-1 balls under the byte-level log, is at most
`(5 M₀ + S · shardQ) / 2 ^ 128 + 3 (c M₀ + S · shardQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
`N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`, `c = S + 11`: the bound of
`verifyBytesPinned_soundness_v6_569_keyed_checked`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFam P k₀ sys) s₀ (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSound P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧ ¬ ExtractedValidBytes k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound hadvK attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (pinnedGrammarFam P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_pinnedFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hkey hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs
    attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
    rw [hma] at hfacc
    have hcov : BatchCoveredPinned (sys.withFixedCommit (attemptL out.1).1) P.bounds.toBounds
        (attemptL out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOf h.2
    exact ⟨⟨f, hf', hfacc⟩, hcov, hst, fun hg => hnot (extractedValidBytes_of_goodValid hma hadm
      hpinOk hmainOk hqn0 s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg)⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness of the pinned byte-level verifier for keys generated from fixed
traces**: under the hypotheses of `verifyBytesPinned_soundness_v6_569_keyed_checked`, the
probability that `verifyBytesPinnedOf` accepts the generated key with the adversary's output while
the family extracted from the final byte-level log, the digest of the generated key and the proof
bytes (`extractBytes` at `θ = 569 / 1024`) does not witness the statement of the decoded preamble
(`StatementWitness`) is at most the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ StatementWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyed_checked_unique hw hck hks
    hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract
