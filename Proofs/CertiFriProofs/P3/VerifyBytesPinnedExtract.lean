import CertiFriProofs.P3.VerifyBytesPinnedKeyedChecked
import CertiFriProofs.P3.GoldilocksExt3PinnedExtract

/-!
# Straight-line extraction for the pinned byte-level verifier with a generated key

`P3/GoldilocksExt3PinnedExtract.lean` proves knowledge soundness of the field-level pinned
verifier for a generated key, with an extractor that reads the field-level log
(`extractPinnedFixed`). This file states the byte-level counterpart.

## The byte-level extractor

`extractBytes k₀ sys θ l d proofBytes` reads the byte-level log `l` of the experiment of
`verifyBytesPinned_soundness_v6_569_keyed_checked` (key generation, the adversary, the byte-level
check), the digest `d` of the generated key (the commitment the key bytes carry) and the proof
bytes. Nothing else: no rewinding, no answer outside `l`.

* **Words**: the byte-level Merkle entries of `l` (a leaf hash of a row of Goldilocks elements,
  or a node hash of two digests: `TranscriptSim.merkleQ`), read as the Merkle entries of the
  field-level oracle with the same answers (`merkleLogOf`); the committed rows under a root are
  those its openings show (`spongeCommittedRow`).
* **Challenges**: `z₀`, `β`, `γ` as the log-strict byte-level challenger samples them
  (`byteChals`: `ByteFaithful.strictLog`, every transcript hash read from `l`, from the `v6`
  initial state of the key `keyWith k₀ d`). This is a function of `l` and the proof bytes, and it
  is computable from them; an accepting run of the byte-level check samples these values
  (`ByteFaithful.exists_faithful`).
* **Selection**: `pinnedSelect` (`Exec/Stark/ExtractPinned.lean`) with these words and
  challenges: per pair (shard, active circuit), a member of the Johnson ball at agreement `θ`
  whose stage-1 coordinates take the pinned values of the proof at `z₀` and whose columns satisfy
  the constraints at `β`, `γ`.

## The residual

`ByteExtractTransfer`: the transcript hybrid for the *knowledge* event. For every computation of
the byte-level check with the proved query count whose accepting runs satisfy `FixedAccepts`,
and every byte-level adversary, there is a field-level adversary with the query counts of the
transcript simulator (`c · M₀` queries, `5 · M₀` squeeze queries) such that the probability that
the byte-level verifier accepts while the byte-level extracted family is not a witness is at most
the probability of the field-level knowledge event (`knowledge_pinnedFixed_v6_569_sq`) plus
`hybridLoss`.

What separates it from the proved hybrid (`ByteLinkHybrid.prob_byteExperiment_le_of_simulator`):
that theorem transfers events of the *attempt* only; its proof forgets the logs. The knowledge
event reads the log. Transferring it needs, in every state the simulator reaches without a bad
entry in either log, and for every field-level oracle `f` that agrees with the final field-level
log and accepts:

1. *challenges*: `byteChals l d pb` is `pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb`.
   The walk of the family grammar (`PinnedWalk.pinned_walk`, `PinnedWalkStark.prefix_joint`)
   proves the equality of these challenges on the way to the verdict, but states only the
   verdict;
2. *words*: for every root the accepted proof names, `spongeCommittedRow (merkleLogOf l)` and
   `spongeCommittedRow` of the final field-level log agree. `SimMerkle.Reach.merkle` gives the
   correspondence of the Merkle entries of the byte-level log and of the coordinate log; the
   field-level verification that follows the simulated adversary adds entries, which must not
   open new rows under these roots (no Merkle hit in a good log);
3. a version of the hybrid whose field-level adversary also returns the byte-level log, so that
   the field-level event can name the byte-level extractor.

With 1 and 2 the candidates of every pair are the same on both sides, and every choice of
candidates is a witness in a good field-level log (`exists_pinnedCand`, `balanced_of_pinnedCand`).

## Results

* `merkleLogOf`, `byteChals`, `extractBytes`: the byte-level extractor.
* `ByteExtractTransfer`: the residual.
* `verifyBytesPinned_knowledge_v6_569_keyed_checked`: under `ByteExtractTransfer` and the
  hypotheses of `verifyBytesPinned_soundness_v6_569_keyed_checked`, the probability that
  `verifyBytesPinnedOf` accepts while the byte-level extracted family does not witness the
  statement is at most the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked`.
* `not_statementWitness_of_not_batchStatementHolds`: the soundness event is contained in the
  knowledge event, for every extractor.
-/

namespace CertiFri.P3.VerifyBytesPinnedExtract

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned CertiFri.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful PinnedWalk VerifyBytesPinnedKeyed
open Polynomial

/-! ## The byte-level extractor -/

/-- The Merkle entries of a byte-level log, as entries of the field-level oracle: a leaf hash of
a row as the hash query of the row in the model, a node hash as the node query, with the same
answer. Other entries are dropped. -/
noncomputable def merkleLogOf {fslots slots : ℕ} (l : Log ByteAns) :
    Log (IdealAns fslots slots 64) :=
  l.filterMap fun e => (TranscriptSim.merkleQ .v6Batch e.1).map fun q =>
    (⟨.other q, e.2⟩ : Sigma (IdealAns fslots slots 64))

/-- **The challenges `z₀`, `β`, `γ` read off a byte-level log** by the log-strict challenger of
the `v6` transcript, for the key `keyWith k₀ d` and the pinned batch `pb`. -/
noncomputable def byteChals (k₀ : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (d : Digest) (pb : PinnedBatch) : GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3 :=
  ((z0Of (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
      pb.batch.preamble).1,
    (lcOf (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
      pb.batch.preamble pb.pinned).1,
    (lcOf (strictLog .v6Batch l) (some (v6BatchInit (keyWith k₀ d))) (sys.withFixedCommit d)
      pb.batch.preamble pb.pinned).2.1)

/-- **The byte-level extractor**: from the byte-level log `l`, the digest `d` of the generated key
and the proof bytes, one tuple of polynomials per pair (shard, active circuit), selected in the
Johnson ball at agreement `θ` under the committed rows of the Merkle entries of `l`, by the values
pinned at `z₀` and by the constraints at `β`, `γ`, for the challenges read off `l`. -/
noncomputable def extractBytes (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (proofBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  pinnedSelect starkModel (sys.withFixedCommit d)
    (starkModel.baseRows
      (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l)))
    θ (pinnedBatchOf proofBytes).batch.proofs (pinnedBatchOf proofBytes).pinned
    (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).1
    (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).2.1
    (byteChals k₀ sys l d (pinnedBatchOf proofBytes)).2.2
    (pinnedBatchOf proofBytes).batch.preamble

/-! ## The residual -/

/-- **The transcript hybrid for the knowledge event** (see the module documentation): for every
computation `verifyM` of the byte-level check of generated keys with the proved query count whose
accepting runs satisfy `FixedAccepts`, every byte-level adversary with at most `Q` queries on the
bytes of every key and every reading `output` of its output, there is a field-level adversary
with at most `c · M₀` queries, at most `5 · M₀` of them squeeze queries
(`M₀ = (N_T + Q) + (N_T + N)`, `c = S + 11`), such that the probability that the byte-level
check accepts (the verdict of the experiment), the claims and messages of the decoded preamble
pass `statementOk`, and the byte-level extracted family (`extractBytes` at `θ = 569 / 1024`) does
not witness the statement, is at most the probability of the knowledge event of the field-level
experiment for that adversary (the event of `knowledge_pinnedFixed_v6_569_sq`, with the arity of
the profile) plus `hybridLoss c (N_T + N) (N_T + Q)`. This is the form of
`ByteLinkHybrid.prob_byteExperiment_le_hybridLoss` for events that read the log. -/
def ByteExtractTransfer (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (s₀ : Digest) : Prop :=
  ∀ verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool,
    ComputesByteVerifier (fixedCheckOf P k₀ sys T)
      (fixedRootQueries starkModel sys T +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM →
    (∀ a l, Outcome (verifyM a) l true l → FixedAccepts P k₀ sys T l a) →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      ∀ output : A → ByteArray × ByteArray × ByteArray,
        ∃ advI : OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64) (Digest × A),
          advI.QueryBound ((P.bounds.shards + 11) *
            ((fixedRootQueries starkModel sys T + Q) + (fixedRootQueries starkModel sys T +
              ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards))) ∧
          advI.QueryBoundOn IsSqueezeQ (5 *
            ((fixedRootQueries starkModel sys T + Q) + (fixedRootQueries starkModel sys T +
              ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards))) ∧
          prob (fun out l => out.2 = true ∧
              Model.statementOk sys
                (Model.preambleClaims (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble.messages = true ∧
              ¬ StatementWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            prob (fun out l =>
                (∃ f : ∀ x, IdealAns 32 (sys.fri.numQueries + 1) 64 x,
                  (∀ x y, l.dlookup x = some y → f x = y) ∧
                    pinnedFixedAccepts s₀ starkModel sys T P.multiArity f
                      (out.1.1, pinnedBatchOf (output out.1.2).2.2) = true) ∧
                  BatchCoveredPinned (sys.withFixedCommit out.1.1) P.bounds.toBounds
                    (pinnedBatchOf (output out.1.2).2.2) ∧
                  Model.statementOk sys
                    (Model.preambleClaims (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                    (pinnedBatchOf (output out.1.2).2.2).batch.preamble.messages = true ∧
                  ¬ StatementWitness starkModel sys T P.bounds
                    (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                    (extractPinnedFixed s₀ starkModel sys T (569 / 1024) P.multiArity l
                      (out.1.1, pinnedBatchOf (output out.1.2).2.2)))
              (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds P.multiArity advI
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] +
              hybridLoss (P.bounds.shards + 11)
                (fixedRootQueries starkModel sys T +
                  ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
                (fixedRootQueries starkModel sys T + Q)

/-! ## Knowledge soundness -/

/-- The event of soundness is contained in the event of knowledge soundness, for every extracted
family: a family that witnesses the statement makes it hold. -/
theorem not_statementWitness_of_not_batchStatementHolds {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    (h : ¬ BatchStatementHolds starkModel sys T B pre)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X]) :
    ¬ StatementWitness starkModel sys T B pre w :=
  fun hw => h ⟨w, hw⟩

/-- **Knowledge soundness of the pinned byte-level verifier for keys generated from fixed traces,
under `ByteExtractTransfer`.** With the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_checked`, there is a computation of the byte-level
check such that, for every byte-level adversary with at most `Q` queries on the bytes of every
key: in the experiment that generates the key from `T`, runs the adversary on its bytes and then
the check, the probability that `verifyBytesPinnedOf` accepts the generated key with the
adversary's claims, messages and proof, against an oracle agreeing with the final log, while the
family extracted from the final byte-level log, the digest of the key and the proof bytes
(`extractBytes` at `θ = 569 / 1024`) does not witness the statement of the decoded preamble
(`StatementWitness`), is at most the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked`. -/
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
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hlink : ByteExtractTransfer P k₀ sys T s₀) :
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
  obtain ⟨advI, hQ, hQs, hle⟩ := hlink verifyM hv hfaith A adv Q hadv output
  rw [hma] at hle
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hle.trans ?_)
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
  have hideal := knowledge_pinnedFixed_v6_569_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm hpinOk
    hmainOk hkey hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs
    (fun p => (p.1, pinnedBatchOf (output p.2).2.2))
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  refine (add_le_add (hideal.trans ?_) le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  refine add_le_add ?_ le_rfl
  have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  linarith

end CertiFri.P3.VerifyBytesPinnedExtract
