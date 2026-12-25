import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractKeyed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtractMulti
import CryptixProofs.CertiFRI.P3.ByteLinkHybridLog
import CryptixProofs.CertiFRI.P3.PinnedWalkMultiChals
import CryptixProofs.CertiFRI.P3.ExtractWords
import CryptixProofs.CertiFRI.P3.CommitOutputsMulti

/-!
# Straight-line extraction for the variable-arity pinned byte-level verifier

Knowledge soundness of `Profile.verifyBytesPinned` for profiles that fold with variable arity,
for keys generated from fixed traces inside the random-oracle experiment, with the byte-level
extractor `VerifyBytesPinnedExtract.extractBytes`, at the bound of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked` and
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, under the same hypotheses.

## The extractor

`extractBytes k₀ sys θ l d proofBytes` reads only the final byte-level log `l` of the experiment
(key generation, the adversary, the check), the digest `d` of the generated key and the proof
bytes:

* the committed rows of the byte-level Merkle entries of `l` (`merkleLogOf`,
  `spongeCommittedRow`);
* the challenges `z₀`, `β`, `γ` of the log-strict challenger of the `v6` transcript from the
  initial state of the key `keyWith k₀ d` (`byteChals`); these do not depend on the arity;
* for every pair (shard, active circuit), a member of the Johnson ball at agreement `θ` whose
  stage-1 coordinates take the values pinned in the proof at `z₀` and whose columns satisfy the
  constraints at `β`, `γ` (`pinnedSelect`, a classical choice).

It does not rewind the adversary and reads no answer outside `l`. It is not an efficient
algorithm: the selection is a choice in a Johnson ball, which an implementation would realise by
list decoding (Guruswami–Sudan) followed by the filter on the pinned values and the constraints;
neither that algorithm nor its running time is part of the statement.

## Proof

The transcript hybrid with the byte-level log
(`ByteLinkHybrid.prob_byteExperiment_le_hybridLoss_log`) for the simulator of the variable-arity
family grammar (`ByteLinkPinnedFixed.fixedSoundM`) bounds the byte-level event by a field-level
event in which the simulation is good. There, for every
field-level oracle `f` that agrees with the final field-level log `L''` and accepts:

* the challenges read off the byte-level log are those of `f`
  (`PinnedWalkMultiChals.byteChals_eq_pinnedChalsOfM`);
* every commitment the accepted proof opens, and the key's digest, are answers of byte-level
  Merkle entries (`CommitOutputs.commitOutputs_of_verifyBatchPinned_any`); so, without a joint hit
  in `L''`, the committed rows under them in `L''` are those of the byte-level Merkle entries
  (`ExtractWords`);
* so the candidates of every pair are the same on both sides, and when `L''` is `GoodValid`
  every candidate family is a witness (`knowledge_pinnedFixed_compact400KBBalanced_all_sq`,
  `knowledge_pinnedFixed_ultraCompact400KBZk_all_sq`).

The deterministic core (`extractedValidBytesM_of_goodValid_of_chals`) holds for either arity and
any grammar of the simulator, given the equality of the challenges.

`Profile.verifyBytesPinned` rejects every hiding profile (`P.zk = true`): a profile with the FRI
parameters of `ultraCompact400KBZk` is covered on the ordinary (non-hiding) proof shape only.

## Results

* `extractedValidBytesM_of_goodValid_of_chals`, `extractedValidBytesM_of_goodValid`: the
  deterministic core, with the validity predicate `ExtractedValidBytes` of
  `P3/VerifyBytesPinnedExtractKeyed.lean`.
* `verifyBytesPinnedMulti_knowledge_keyed_of_ideal`: the byte-level bound for any variable-arity
  profile from the field-level bound of `GoodValid`.
* `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique`,
  `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked`,
  `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique`,
  `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked`: **knowledge soundness at the two `EP1`
  presets, at the soundness bound**, every hypothesis a runnable `Bool` check or the query bound
  of the model.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed VerifyBytesPinnedExtract IdealCoords
  TranscriptSim ExtractWords CommitOutputs PinnedWalkMultiChals PinnedWalkMulti
  VerifyBytesPinnedMultiKeyed ChainCoupling
open Polynomial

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

/-- A digest the Merkle hasher of the avoiding oracle outputs is the answer of a byte-level Merkle
entry of the log. -/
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

/-- **The deterministic core, for either arity and any grammar of the simulator.** In a state the
transcript simulator of a grammar `G` reaches, with a field-level log `L` that carries the
coordinate log and holds no query without a coordinate there, a byte-level log on which the check
accepts the attempt `(d, pb)`, and a final field-level log `L''` extending `L` that is
`GoodValid`: for every oracle `f` that agrees with `L''` and accepts, and whose challenges are
those read off the byte-level log (`hch`), the byte-level extracted family is valid. -/
theorem extractedValidBytesM_of_goodValid_of_chals (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {G : Grammar} {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch G s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hpre : L <+: L'') (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hch : byteChals k₀ sys lb d pb = pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb)
    (hgood : GoodValid s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytes k₀ sys T P.bounds θ lb d pb := by
  obtain ⟨hnoHit, hall⟩ := hgood
  obtain ⟨hsz, hst1, hcand, hvalid⟩ := hall f hf hfacc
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
      have hs := hacc.2 (avoid lb v) (avoid_agrees lb v)
      rw [Bool.and_eq_true] at hs
      have hq : 0 < (sys.withFixedCommit d).fri.numQueries := hqn
      obtain ⟨h₁, h₂, -⟩ := commitOutputs_of_verifyBatchPinned_any (multiArity := P.multiArity)
        (sys := sys.withFixedCommit d) hq hs.2 hk
      exact ⟨h₁, h₂⟩
    obtain ⟨v₁, hv₁⟩ := exists_ne_digest pb.batch.proofs[k].stage1Commit
    obtain ⟨v₂, hv₂⟩ := exists_ne_digest pb.batch.proofs[k].stage2Commit
    exact ⟨answer_of_isHashOutput hv₁ (hout v₁).1,
      answer_of_isHashOutput hv₂ (hout v₂).2⟩
  have hkey : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digest d
    have h : Merkle.root (baseHasherOf .v6Batch (avoid lb v)) (fixedMatsF starkModel sys T) = d :=
      hacc.1 (avoid lb v) (avoid_agrees lb v)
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

/-- **The deterministic core for the variable-arity family grammar.** In a state the transcript
simulator of `pinnedGrammarFamM` reaches with no bad entry in either log, with a field-level log
`L` that carries the coordinate log and holds no query without a coordinate there, a byte-level
log on which the check accepts `(d, pb)`, and a final field-level log `L''` extending `L` that is
`GoodValid`: for every oracle that agrees with `L''` and accepts, the byte-level extracted family
is valid. -/
theorem extractedValidBytesM_of_goodValid (hma : P.multiArity = true) {L₀ : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < sys.fri.numQueries) (s₀ : Digest)
    {θ : ℝ} {lb : Log ByteAns} {st : St 32 (sys.fri.numQueries + 1)}
    {l2 : CLog 32 (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)}
    {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'') (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x)
    (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T P.multiArity f (d, pb) = true)
    (hgood : GoodValid s₀ starkModel sys T θ P.bounds P.multiArity L'' (d, pb)) :
    ExtractedValidBytes k₀ sys T P.bounds θ lb d pb := by
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hpre)
  have hch : byteChals k₀ sys lb d pb =
      pinnedChalsOf s₀ starkModel (sys.withFixedCommit d) f pb :=
    byteChals_eq_pinnedChalsOfM (T := T) hma hadm hpinOk hmainOk le_rfl s₀ hr hco hb hb' hacc f hfL
  exact extractedValidBytesM_of_goodValid_of_chals hqn s₀ hr hco hkeys hpre hacc f hf hfacc hch
    hgood

end Core

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for generated keys, variable arity, from
the field-level bound of `GoodValid`.** For a profile that folds with variable arity, a template
key passing the wire and key checks, and a system passing the admissibility checks at some list
bound `L₀`: the byte-level bound of `verifyBytesPinnedMulti_keyed_of_ideal` holds for the event
that the verifier accepts while the family extracted at agreement `θ` from the final byte-level
log is not valid (`ExtractedValidBytes`), whenever the field-level variable-arity verifier for
keys generated from `T` has, for every adversary with at most `Q` queries of which at most `Qs`
squeeze, the bound `(Qs + SQ) · (3 / 4) / 2 ^ 128 + 3 (Q + SQ + N_T) ^ 2 / (2 |D|)` for the event
that it accepts while the final log is not `GoodValid` at `θ` (`hideal`, needed only when the FRI
parameters of the key are those of the profile). -/
theorem verifyBytesPinnedMulti_knowledge_keyed_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
              BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                (attempt out.1).2 ∧
              Model.statementOk sys (Model.preambleClaims (attempt out.1).2.batch.preamble)
                (attempt out.1).2.batch.preamble.messages = true ∧
              ¬ GoodValid s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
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
              ¬ ExtractedValidBytes k₀ sys T P.bounds θ l out.1.1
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
  have hdec := decodeKey_keyWith hw hck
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
  obtain ⟨hqn0, hideal⟩ := hideal hf
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧ ¬ ExtractedValidBytes k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attemptL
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
      (pinnedGrammarFamM P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL := rfl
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
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
    have hcov : BatchCoveredPinned (sys.withFixedCommit (attemptL out.1).1) P.bounds.toBounds
        (attemptL out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOf h.2
    have hfacc' := hfacc
    rw [hma] at hfacc'
    refine ⟨⟨f, hf', hfacc'⟩, hcov, hst, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesM_of_goodValid hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys hb hb'
      hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
with the stage-1 tuples determined by the byte-level log, at the `EP1` preset
`FriParams.compact400KBBalanced`** (`logBlowup 4`, `58` queries, query proof of work `28`, arity
up to `8`). The hypotheses are those of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`: the key template `k₀` passes the executable
wire check and the checks of a key with one commitment root and describes a pinned system `sys`
passing the checks of an admissible key at `L = 8` and the integer balance check; `T` passes
the shape check of fixed traces; the profile has the statement checks on. For every byte-level
adversary with at most `Q` queries on the bytes of every key, outputting claims, messages and a
proof: the probability that `verifyBytesPinnedOf` accepts the generated key with the adversary's
output while the family extracted at `θ = 77 / 256` from the final byte-level log, the digest of the
key and the proof (`ExtractedValidBytes`) does not witness the statement of the decoded
preamble, or its stage-1 tuples are not the only pinned members of their stage-1 balls, is at
most the bound of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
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
              ¬ ExtractedValidBytes k₀ sys T P.bounds (77 / 256) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledge_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixed_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri) hadm
          hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the `EP1` preset `FriParams.compact400KBBalanced`** (`logBlowup 4`, `58` queries, query proof
of work `28`, arity up to `8`). Under the hypotheses of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, the
probability that `verifyBytesPinnedOf` accepts the generated key with the adversary's output
while the family extracted from the final byte-level log, the digest of the generated key and the
proof bytes (`extractBytes` at `θ = 77 / 256`) does not witness the statement of the decoded
preamble (`StatementWitness`) is at most the bound of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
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
                (extractBytes k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique hw hck hks
    hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
with the stage-1 tuples determined by the byte-level log, at the FRI parameters of the `EP1`
preset `FriParams.ultraCompact400KBZk`** (`logBlowup 4`, `55` queries, query proof of work `30`,
arity up to `8`), on the ordinary (non-hiding) proof shape: `Profile.verifyBytesPinned` accepts
nothing for a hiding profile. The hypotheses are those of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`: the key template `k₀` passes the executable
wire check and the checks of a key with one commitment root and describes a pinned system `sys`
passing the checks of an admissible key at `L = 10` and the integer balance check; `T` passes
the shape check of fixed traces; the profile has the statement checks on. For every byte-level
adversary with at most `Q` queries on the bytes of every key, outputting claims, messages and a
proof: the probability that `verifyBytesPinnedOf` accepts the generated key with the adversary's
output while the family extracted at `θ = 37 / 128` from the final byte-level log, the digest of the
key and the proof (`ExtractedValidBytes`) does not witness the statement of the decoded
preamble, or its stage-1 tuples are not the only pinned members of their stage-1 balls, is at
most the bound of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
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
              ¬ ExtractedValidBytes k₀ sys T P.bounds (37 / 128) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledge_keyed_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixed_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri) hadm
          hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`** (`logBlowup 4`, `55`
queries, query proof of work `30`, arity up to `8`), on the ordinary (non-hiding) proof shape:
`Profile.verifyBytesPinned` accepts nothing for a hiding profile. Under the hypotheses of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, the
probability that `verifyBytesPinnedOf` accepts the generated key with the adversary's output
while the family extracted from the final byte-level log, the digest of the generated key and the
proof bytes (`extractBytes` at `θ = 37 / 128`) does not witness the statement of the decoded
preamble (`StatementWitness`) is at most the bound of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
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
                (extractBytes k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique hw hck hks
    hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti
