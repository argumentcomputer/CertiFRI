import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed
import CryptixProofs.CertiFRI.P3.ByteLinkHybridLogCost
import CryptixProofs.CertiFRI.P3.UnpinnedTightBound

/-!
# Straight-line extraction for the variable-arity pinned byte-level verifier at the tight bound

The knowledge theorems of `P3/VerifyBytesPinnedExtractMulti.lean`,
`P3/VerifyBytesPinnedExtractMultiField.lean` (keys generated from fixed traces, variable arity, at
the two `EP1` presets) and of `P3/VerifyBytesPinnedExtractNoFixed.lean` (keys without fixed
traces, binary at `v6` and variable arity at the two `EP1` presets), with their hypotheses and
events, for every adversary with at most `Q` queries and every `W` bounding its transcript load on
every key (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound
`tightBound S N_T N SQ Q W` (`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`;

for a key without fixed traces `N_T = 0`: `tightBound S 0 N SQ Q W`, with `M₀ = Q + N` and
`M = N (S + 10) + W + 9 Q`.

## Proof

That of the earlier theorems, with the transcript hybrid with the byte-level log charged at the
weighted cost `M` of the byte-level experiment
(`ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log`): the simulators of the grammars of
the variable-arity pinned verifier (`pinnedGrammarFamM`, `pinnedGrammarM`) and of the binary one
(`pinnedGrammar`) read each message from its own bytes, so they answer the byte-level query `x`
with at most `transcriptLoad .v6Batch (S + 1) x + 9` coordinate queries
(`queryBound_simStep_load`); key generation and the adversary have weighted cost
`N_T (S + 10) + W + 9 Q` (`queryCost_keyedAdversary`), the verifier `S + 10` per query, and the
simulated adversary returning the log makes at most `M` field-level queries
(`TranscriptSimulator.queryBound_adversaryLog_of_cost`).

Every adversary with at most `Q` queries has transcript load at most `Q (S + 1)`, and there the
tight bound is at most the earlier one (`TightBound.tightBound_le_c`,
`TightBound.tightBound_noFixed_le_c`): the earlier theorems follow (`_of_tight`).

## Main results

* `verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight`,
  `verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight`,
  `VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight`: the
  byte-level tight bounds from the field-level ones.
* `verifyBytesPinned_knowledge{,Field}_{ep1Balanced,ep1UltraZk}_keyed_checked{_unique,}_tight`.
* `verifyBytesPinned_knowledgeField_{v6_569,ep1Balanced,ep1UltraZk}_noFixed{_unique,,_plain}_tight`.
* the corresponding `_of_tight` corollaries.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed VerifyBytesPinnedExtract IdealCoords
  TranscriptSim ExtractWords CommitOutputs PinnedWalkMultiChals PinnedWalkMulti
  VerifyBytesPinnedMultiKeyed ChainCoupling TightBound

/-! ## Keys generated from fixed traces -/

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for generated keys, variable arity, from
the field-level bound of `GoodValid`, at the tight bound**: the hypotheses and the event of
`verifyBytesPinnedMulti_knowledge_keyed_of_ideal`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytes k₀ sys T P.bounds θ l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  obtain ⟨hqn0, hideal⟩ := hideal hf
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ P.bounds.shards + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (tightQueries P.bounds.shards NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversary k₀ sys T P.bounds.shards hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  have hcost : ∀ s l x,
      (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) :=
    fun s _ x => by
      have h := queryBound_simStep_load DigestWords.digestWords .v6Batch _
        (pinnedGrammarFamM_parsesBytes P k₀ sys) s₀ s x
      rwa [pinnedGrammarFamM_maxDigests] at h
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
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E cont hcont
  have hQ := S.queryBound_adversaryLog_of_cost hcost attempt hM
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
  refine add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal'.trans ?_)) le_rfl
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

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for generated
keys, variable arity, from the field-level bound of `GoodValidField`, at the tight bound**: the
hypotheses and the event of `verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal`, for an
adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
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
              ¬ GoodValidField s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds θ l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  obtain ⟨hqn0, hideal⟩ := hideal hf
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ P.bounds.shards + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (tightQueries P.bounds.shards NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversary k₀ sys T P.bounds.shards hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  have hcost : ∀ s l x,
      (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) :=
    fun s _ x => by
      have h := queryBound_simStep_load DigestWords.digestWords .v6Batch _
        (pinnedGrammarFamM_parsesBytes P k₀ sys) s₀ s x
      rwa [pinnedGrammarFamM_maxDigests] at h
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    ¬ ExtractedValidBytesField k₀ sys T P.bounds θ l a.1 a.2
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
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hcost hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E cont hcont
  have hQ := S.queryBound_adversaryLog_of_cost hcost attempt hM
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
    obtain ⟨hchk, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal'.trans ?_)) le_rfl
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
    have hcov : BatchCoveredPinned (sys.withFixedCommit (attemptL out.1).1) P.bounds.toBounds
        (attemptL out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOf h.2
    have hfacc' := hfacc
    rw [hma] at hfacc'
    refine ⟨⟨f, hf', hfacc'⟩, hcov, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesFieldM_of_goodValidField hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys
      hb hb' hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-! ## The `EP1` instances, keys generated from fixed traces -/

/-- **`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique` at the tight bound**: its
hypotheses and event, at
the `EP1` preset `FriParams.compact400KBBalanced`, for an adversary with at most `Q` queries and
transcript load at most `W` on every
key, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytes k₀ sys T P.bounds (77 / 256) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixed_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri) hadm
          hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked` at the tight bound**: its hypotheses
and event, at
the `EP1` preset `FriParams.compact400KBBalanced`, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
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
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight
    {P : Profile} {k₀ : Key}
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked` from the tight form: every adversary
with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight {P : Profile} {k₀ : Key}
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight hw hck hks
    hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- **`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique` at the tight bound**: its
hypotheses and event, at
the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk` (non-hiding proof shape), for
an adversary with at most `Q` queries and transcript load at most `W` on every
key, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytes k₀ sys T P.bounds (37 / 128) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixed_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri) hadm
          hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked` at the tight bound**: its hypotheses
and event, at
the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk` (non-hiding proof shape), at
the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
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
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight
    {P : Profile} {k₀ : Key}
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked` from the tight form: every adversary with
at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight {P : Profile} {k₀ : Key}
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight hw hck hks
    hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique` at the tight bound**: its
hypotheses and event, at
the `EP1` preset `FriParams.compact400KBBalanced`, for an adversary with at most `Q` queries and
transcript load at most `W` on every
key, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (77 / 256) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixedField_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri)
          hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked` at the tight bound**: its
hypotheses and event, at
the `EP1` preset `FriParams.compact400KBBalanced`, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ FieldWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (77 / 256) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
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
              ¬ FieldWitness starkModel sys T P.bounds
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight hw hck
    hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique` at the tight bound**: its
hypotheses and event, at
the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk` (non-hiding proof shape), for
an adversary with at most `Q` queries and transcript load at most `W` on every
key, at the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (37 / 128) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixedField_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri)
          hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked` at the tight bound**: its
hypotheses and event, at
the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk` (non-hiding proof shape), at
the bound `tightBound S N_T N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ FieldWitness starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble
                (extractBytes k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (37 / 128) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked` from the tight form: every adversary
with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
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
              ¬ FieldWitness starkModel sys T P.bounds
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight hw hck
    hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_le_c P.bounds.shards NT N SQ Q)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteFaithful IdealCoords TranscriptSim ExtractWords CommitOutputs ChainCoupling
  VerifyBytesPinnedExtract VerifyBytesPinnedNoFixed PinnedWalk TightBound
open Polynomial

/-! ## Keys without fixed traces -/

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key
without fixed traces, from the field-level bound, at the tight bound**: the hypotheses of
`verifyBytesPinnedKey_knowledgeField_of_ideal` for a grammar `Gr` that reads each message from its
own bytes and carries at most `S + 1` digests per message, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinnedKey_knowledgeField_of_ideal_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {Gr : Grammar}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hG : ParsesBytes Gr) (hGr : Gr.maxDigests = P.bounds.shards + 1) (s₀ : Digest)
    (hsound : ∀ l st l' L pb,
      Reach DigestWords.digestWords .v6Batch Gr s₀ l st l' →
      CoordsOf (idealCoords 32 (sys.fri.numQueries + 1) 64) L l' →
      ¬ HybridBad (prefixDigest Gr.initBytes) l → ¬ SpongeBad s₀ L →
      StrictAccepts P k sys l pb →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb = true ∧
          byteChalsKey k sys l pb = pinnedChalsOf s₀ starkModel sys f pb)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f
                  (attempt out.1) = true) ∧
              BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidFieldNF s₀ starkModel sys (emptyTrace sys) θ P.bounds P.multiArity l
                (attempt out.1))
          (batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds θ l (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithful P k sys
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  let attempt : A → PinnedBatch := fun a => pinnedBatchOf (output a).2.2
  have hred : ∀ out l, Outcome (byteExperiment verifyM (adv (encodeKey k)) attempt) [] out l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
          (output out.1).2.2 = true) → sys.fri = P.fri ∧ out.2 = true := by
    intro out l hout ⟨G, hG, hacc⟩
    obtain ⟨-, -, key', sys', -, -, pb, hk', hs', hf', -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesPinnedOf_accepts hacc
    rw [hdec] at hk'
    cases hk'
    rw [hks] at hs'
    cases hs'
    have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
    refine ⟨hf', ?_⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    show P.pinnedBatchCheckOf k sys G (pinnedBatchOf (output out.1).2.2) = true
    rw [hbo]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE.1).1).trans ?_
    rw [prob_false]
    exact tightBound_nonneg _ _ _ _ _ _
  obtain ⟨hqn0, hideal⟩ := hideal hf
  have hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ P.bounds.shards + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k)) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (tightQueries P.bounds.shards 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      ((hload (encodeKey k)).add_const (hadv (encodeKey k)) 9) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch Gr s₀ (prefixDigest Gr.initBytes)
    (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb)
    (StrictAccepts P k sys)
    (fun l st l' L pb hr hco hb hb' hacc f hf => (hsound l st l' L pb hr hco hb hb' hacc f hf).1)
  have hcost : ∀ s l x,
      (S.step s l x).QueryBound (transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9) :=
    fun s _ x => by
      have h := queryBound_simStep_load DigestWords.digestWords .v6Batch Gr hG s₀ s x
      rwa [hGr] at h
  let E : Log ByteAns → PinnedBatch → Prop := fun l pb =>
    ¬ ExtractedValidBytesKeyField k sys P.bounds θ l pb
  let attemptL : A × Log ByteAns → PinnedBatch := fun p => attempt p.1
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity (.pure a)
      attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hcost hv hfaith (adv (encodeKey k))
    (hadv (encodeKey k)) attempt hM E cont hcont
  have hQ := S.queryBound_adversaryLog_of_cost hcost attempt hM
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch Gr s₀ s x)
    hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE =>
    ⟨(hred out l hout hE.1).2, hE.2⟩).trans (hmain.trans ?_)
  refine le_tightBound_zero_of_le
    (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal') le_rfl)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  have hcov : BatchCoveredPinned sys P.bounds.toBounds (attemptL out.1) := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    exact batchCoveredPinned_of_pinnedBatchCheckOf (hV G0 hG0)
  refine ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot ?_⟩
  have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y h =>
    hf' x y (dlookup_of_prefix h hpre)
  exact extractedValidBytesKeyField_of_goodValid hqn0 s₀ hr hco hkeys hpre hAcc f hf' hfacc
    (hsound _ _ _ _ _ hr hco hb hb' hAcc f hfL).2 hg

/-! ## The instances, keys without fixed traces -/

/-- **`verifyBytesPinned_knowledgeField_v6_569_noFixed_unique` at the tight bound**: its hypotheses
and event, for a key
without fixed traces, binary, at `v6` (`logBlowup 2`, at least `128` queries, query proof of work
`20`), for an adversary with at most `Q` queries and transcript load
at most `W` on every key, at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinnedKey_knowledgeField_of_ideal_tight (Gr := PinnedWalk.pinnedGrammar P k sys) hw
    hck hks (pinnedGrammar_parsesBytes P k sys) rfl s₀
    (soundChals_binary hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
    fun hf => ⟨by rw [hf]; omega, fun hadv hadvS attempt => by
      rw [hma]
      exact GoldilocksExt3.knowledge_pinnedFieldNF_v6_569_all_sq P.bounds s₀ sys (emptyTrace sys)
        (preprocessedIndices_getD_eq_none hnf) (hf ▸ hbl) (hf ▸ hqn) (hf ▸ hqpow) hadm hpinOk
        hmainOk le_rfl le_rfl (hf ▸ hcpow) (by rw [hf, hqpow]; norm_num) (by norm_num) hadv
        hadvS attempt⟩

/-- **`verifyBytesPinned_knowledgeField_v6_569_noFixed` at the tight bound**: its hypotheses and
event, binary, at `v6` (`logBlowup 2`, at least `128` queries, query proof of work `20`), at the
bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (569 / 1024) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_v6_569_noFixed_plain` at the tight bound**: its hypotheses
and event, binary, at `v6` (`logBlowup 2`, at least `128` queries, query proof of work `20`),
at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (569 / 1024) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ =>
      ⟨⟨G, hG, hacc⟩, fun hv' => hnot (plain_of_extractedValid hw hck hks hnf hplainC hacc hv').2⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique` from the tight form: every adversary
with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_noFixed` from the tight form: every adversary with at
most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (569 / 1024) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_tight hw hck hks hnf
    hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_noFixed_plain` from the tight form: every adversary
with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (569 / 1024) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀ hplainC
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique` at the tight bound**: its
hypotheses and event, for a key
without fixed traces, at the FRI parameters of the `EP1` preset `FriParams.compact400KBBalanced`,
variable arity, for an adversary with at most `Q` queries and transcript load
at most `W` on every key, at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinnedKey_knowledgeField_of_ideal_tight (Gr := PinnedWalkMulti.pinnedGrammarM P k sys)
    hw hck hks (pinnedGrammarM_parsesBytes P k sys) rfl s₀
    (soundChals_multi (VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfri) hadm hpinOk
      hmainOk le_rfl le_rfl s₀)
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt => by
        rw [VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfri]
        exact GoldilocksExt3.knowledge_pinnedFieldNF_compact400KBBalanced_all_sq P.bounds s₀ sys
          (emptyTrace sys) (preprocessedIndices_getD_eq_none hnf) (hf.trans hfri) hadm hpinOk
          hmainOk le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed` at the tight bound**: its hypotheses
and event, at the FRI parameters of the `EP1` preset `FriParams.compact400KBBalanced`, variable
arity, at the
bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (77 / 256) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain` at the tight bound**: its
hypotheses and event, at the FRI parameters of the `EP1` preset `FriParams.compact400KBBalanced`,
variable arity,
at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (77 / 256) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ =>
      ⟨⟨G, hG, hacc⟩, fun hv' => hnot (plain_of_extractedValid hw hck hks hnf hplainC hacc hv').2⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed` from the tight form: every adversary with
at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (77 / 256) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight hw hck hks
    hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (77 / 256) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀ hplainC
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique` at the tight bound**: its
hypotheses and event, for a key
without fixed traces, at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`,
variable arity, for an adversary with at most `Q` queries and transcript load
at most `W` on every key, at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinnedKey_knowledgeField_of_ideal_tight (Gr := PinnedWalkMulti.pinnedGrammarM P k sys)
    hw hck hks (pinnedGrammarM_parsesBytes P k sys) rfl s₀
    (soundChals_multi (VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfri) hadm hpinOk
      hmainOk le_rfl le_rfl s₀)
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt => by
        rw [VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfri]
        exact GoldilocksExt3.knowledge_pinnedFieldNF_ultraCompact400KBZk_all_sq P.bounds s₀ sys
          (emptyTrace sys) (preprocessedIndices_getD_eq_none hnf) (hf.trans hfri) hadm hpinOk
          hmainOk le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed` at the tight bound**: its hypotheses and
event, at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, variable arity, at
the
bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (37 / 128) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain` at the tight bound**: its
hypotheses and event, at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`,
variable arity,
at the bound `tightBound S 0 N SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (37 / 128) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ =>
      ⟨⟨G, hG, hacc⟩, fun hv' => hnot (plain_of_extractedValid hw hck hks hnf hplainC hacc hv').2⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique` from the tight form: every
adversary with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedValidBytesKeyField k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed` from the tight form: every adversary with
at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitness starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (extractBytesKey k sys (37 / 128) l (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight hw hck hks
    hnf hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

/-- `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain` from the tight form: every adversary
with at most `Q` queries has
transcript load at most `Q (S + 1)`, and there the tight bound is at most the bound with
`c = S + 11`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hplainC : Admissible.constraintsPlainOk sys = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys (37 / 128) l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀ hplainC
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    (h A adv Q (Q * (P.bounds.shards + 1)) hadv
      (fun vk => queryCost_transcriptLoad (hadv vk) .v6Batch (P.bounds.shards + 1)) output).trans
      (tightBound_noFixed_le_c P.bounds.shards N SQ Q)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed
