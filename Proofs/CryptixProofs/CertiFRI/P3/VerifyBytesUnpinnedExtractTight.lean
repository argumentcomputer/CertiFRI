import CryptixProofs.CertiFRI.P3.UnpinnedTightBound
import CryptixProofs.CertiFRI.P3.ByteLinkHybridLogCost
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractNoFixed

/-!
# Straight-line extraction for the one-shard unpinned byte-level verifier at the tight bound

The knowledge theorems of `P3/VerifyBytesUnpinnedExtract.lean`,
`P3/VerifyBytesUnpinnedExtractMulti.lean`, `P3/VerifyBytesUnpinnedExtractMultiFast.lean` and
`P3/VerifyBytesUnpinnedExtractNoFixed.lean`, with their hypotheses, extractors and events, for
every adversary with at most `Q` queries and every `W` bounding its transcript load on every key
(`QueryCost (transcriptLoad .v6Batch 2) W`), at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W` (`P3/UnpinnedTightBound.lean`):

`(5 M₀ + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`,
`M = 11 (2 N_T + N) + W + 9 Q`,

with `N_T = 0` for keys without fixed traces.

## Proof

That of the earlier theorems, with the transcript hybrid with the byte-level log charged at the
weighted cost `M` of the byte-level experiment
(`ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log`): the simulators of the unpinned
grammars answer the byte-level query `x` with at most `transcriptLoad .v6Batch 2 x + 9` coordinate
queries (`queryBound_simStep_load`; the grammars read each message from their own bytes and carry
at most `S + 1 = 2` digests per message), key generation and the adversary have weighted cost
`11 N_T + W + 9 Q` (`TightBound.queryCost_keyedAdversaryU`), and the verifier eleven per query, so
the simulated adversary returning the log makes at most `M` field-level queries
(`TranscriptSimulator.queryBound_adversaryLog_of_cost`).

Every adversary with at most `Q` queries has transcript load at most `2 Q`
(`TightBound.queryCost_transcriptLoad`), and there the tight bound is at most the earlier one
(`TightBound.tightBoundE_one_le`, `TightBound.tightBoundE_noFixed_le`).

## Main results

* `verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight`, `..._keyed_unique_tight`,
  `..._keyed_tight`: binary folding, generated keys.
* `verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight`,
  `verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight`, and their instances at
  `ep1Balanced`, `ep1UltraZk`, `ep1Fast` (`_keyed_field_tight`, `_keyed_unique_tight`,
  `_keyed_tight`).
* `verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight`,
  `verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight`, and
  `verifyBytes_oneShard_knowledge_{v6_569, ep1Balanced, ep1UltraZk, ep1Fast}_noFixed_field_tight`:
  keys without fixed traces.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk VerifyBytesPinnedKeyed
  VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed VerifyBytesPinnedNoFixed IdealCoords
  TranscriptSim ExtractWords CommitOutputs UnpinnedWalkChals ChainCoupling
  VerifyBytesPinnedExtract TightBound
open Polynomial

/-- The number of field slots of the transcript simulator, `max 32 (fslotsBound sys 3)`, is
positive. -/
private theorem neZero_max32T (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩

attribute [local instance] neZero_max32T

/-- The family grammar of the unpinned verifier carries at most `S + 1` digests per message. -/
theorem unpinnedGrammarFam_maxDigestsU (Tl : FriTail) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) :
    (unpinnedGrammarFam Tl P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

/-! ## Binary folding, generated keys -/

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, with balance in the field, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_v6_569_keyed_field`, for an adversary with at most `Q` queries and
transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSound P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s _ x => (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarFam_parsesBytes binaryTail P k₀ sys) s₀ s x).mono
      (le_of_eq (by rw [unpinnedGrammarFam_maxDigestsU, hshards1]))
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attemptL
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
      (unpinnedGrammarFam binaryTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_tensorFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hT hshards1 (by rw [Key.toSystem_maxLogDegree hks, hbl']; decide) (le_max_right _ _)
    le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  unfold tightBoundE
  refine add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedFieldValidBytesU_of_goodValid hma hNp
    hqn0 s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, with the stage-1 tuple determined by the byte-level log and the openings, at the tight
bound**: the hypotheses and the event of `verifyBytes_oneShard_knowledge_v6_569_keyed_unique`, for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSound P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s _ x => (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarFam_parsesBytes binaryTail P k₀ sys) s₀ s x).mono
      (le_of_eq (by rw [unpinnedGrammarFam_maxDigestsU, hshards1]))
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ ExtractedValidBytesU k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attemptL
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
      (unpinnedGrammarFam binaryTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_tensorFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hT hshards1 (by rw [Key.toSystem_maxLogDegree hks, hbl']; decide) (le_max_right _ _)
    le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  unfold tightBoundE
  refine add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedValidBytesU_of_goodValid hma hNp hqn0
    hkey s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg hst)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_v6_569_keyed` (the family `extractBytesU` at `θ = 569 / 1024` does
not witness the statement of one shard), at the bound of
`verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
                (batchOf (output out.1.2).2.2).preamble
                (extractBytesU k₀ sys (569 / 1024) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-! ## Variable arity, generated keys -/

/-- **Knowledge soundness of the one-shard variable-arity byte-level verifier for generated keys,
from the field-level bound, at the tight bound**: the hypotheses of
`verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal` and one shard, for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds l (attempt out.1))
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes)
    (fun f a => tensorFixedMultiAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSoundM P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s _ x => (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarFam_parsesBytes multiTail P k₀ sys) s₀ s x).mono
      (le_of_eq (by rw [unpinnedGrammarFam_maxDigestsU, hshards1]))
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attemptL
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
      (unpinnedGrammarFam multiTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
      (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  unfold tightBoundE
  refine add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal') le_rfl
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedFieldValidBytesUM_of_goodValid hma hNp
    hqn0 s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg)⟩

/-- **Knowledge soundness of the one-shard variable-arity byte-level verifier for generated keys,
with the stage-1 tuple determined by the byte-level log, from the field-level bound, at the tight
bound**: the hypotheses of `verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal` and one
shard, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ} {θ : ℝ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × Batch,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                tensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidUMulti s₀ starkModel sys T θ P.bounds.toBounds l (attempt out.1))
          (batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesU k₀ sys T P.bounds θ l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]
    exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × Batch := fun p => (p.1, batchOf (output p.2).2.2)
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 NT N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryU k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam multiTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam multiTail P k₀ sys).initBytes)
    (fun f a => tensorFixedMultiAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSoundM P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s _ x => (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarFam_parsesBytes multiTail P k₀ sys) s₀ s x).mono
      (le_of_eq (by rw [unpinnedGrammarFam_maxDigestsU, hshards1]))
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ ExtractedValidBytesU k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (Digest × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((Digest × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attemptL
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
      (unpinnedGrammarFam multiTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentTensorMultiFixed s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    refine ⟨?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  unfold tightBoundE
  refine add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal') le_rfl
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedValidBytesUM_of_goodValid hma hNp hqn0
    hkey s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg hst)⟩


/-! ## Keys without fixed traces -/

/-- **Knowledge soundness of the one-shard binary byte-level verifier for a key without fixed
traces, from the field-level bound, at the tight bound**: the hypotheses of
`verifyBytesUnpinned_knowledge_noFixed_field_of_ideal` and one shard, for an adversary with at
most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (_ : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            (∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidUSys s₀ starkModel sys (emptyTrace sys) θ P.bounds.toBounds l
                (attempt out.1))
          (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds adv
            attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P k sys
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
      rw [hdec] at hk'
      cases hk'
      rw [hks] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  let attempt : A → Batch := fun a => batchOf (output a).2.2
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k)) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      ((hload (encodeKey k)).add_const (hadv (encodeKey k)) 9) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammar P k sys) s₀
    (prefixDigest (unpinnedGrammar P k sys).initBytes)
    (fun f b => batchTensorPrunedSpongeAccepts s₀ starkModel sys f b)
    (StrictAcceptsBatch P k sys)
    (fixedKeySound hma hNp (le_max_left _ _) le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s _ x => (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammar_parsesBytes P k sys) s₀ s x).mono
      (le_of_eq (by rw [unpinnedGrammar_maxDigests, hshards1]))
  let E : Log ByteAns → Batch → Prop := fun l b =>
    ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l b
  let attemptL : A × Log ByteAns → Batch := fun p => attempt p.1
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hcost hv hfaith (adv (encodeKey k))
    (hadv _) attempt hM E cont hcont
  have hQ := S.queryBound_adversaryLog_of_cost hcost attempt hM
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (unpinnedGrammar P k sys) s₀ s x) hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheck hacc
    rw [hdec] at hk'
    cases hk'
    rw [hks] at hs'
    cases hs'
    have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    show P.batchCheckOf k sys G (batchOf (output out.1).2.2) = true
    rw [hbo]
    exact hchk
  refine le_tightBoundE_zero_of_le
    (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal') le_rfl)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1) :=
    Profile.batchCovered_of_batchCheckOf (hV G0 hG0)
  refine ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot ?_⟩
  have hw' := extractedOneShardFieldValidBytesK_of_goodValid hma hNp hqn0 s₀ hr hco hkeys hb hb'
    hpre hAcc f hf' hfacc hg
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hg.2 f hf' hfacc
  exact extractedFieldValidBytesK_of_oneShard hpre' hhdr1 hw'

/-- **Knowledge soundness of the one-shard variable-arity byte-level verifier for a key without
fixed traces, from the field-level bound, at the tight bound**: the hypotheses of
`verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal` and one shard, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A}
      {Q Qs : ℕ}, adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs → ∀ attempt : A → Batch,
        prob (fun out l =>
            (∃ f : ∀ x, IAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                  true) ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidUSysMulti s₀ starkModel sys (emptyTrace sys) θ P.bounds.toBounds l
                (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P k sys
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
      rw [hdec] at hk'
      cases hk'
      rw [hks] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqP
  let attempt : A → Batch := fun a => batchOf (output a).2.2
  have hκ : ∀ x, transcriptLoad .v6Batch 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Batch 2 x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k)) attempt).QueryCost
      (fun x => transcriptLoad .v6Batch 2 x + 9) (tightQueries 1 0 N Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Batch 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      ((hload (encodeKey k)).add_const (hadv (encodeKey k)) 9) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarM P k sys) s₀
    (prefixDigest (unpinnedGrammarM P k sys).initBytes)
    (fun f b => batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b)
    (StrictAcceptsBatch P k sys)
    (fixedKeySoundM hma hNp (le_max_left _ _) le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Batch 2 x + 9) :=
    fun s _ x => (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (unpinnedGrammarM_parsesBytes P k sys) s₀ s x).mono
      (le_of_eq (by rw [unpinnedGrammarM_maxDigests, hshards1]))
  let E : Log ByteAns → Batch → Prop := fun l b =>
    ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds θ l b
  let attemptL : A × Log ByteAns → Batch := fun p => attempt p.1
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
      (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hcost hv hfaith (adv (encodeKey k))
    (hadv _) attempt hM E cont hcont
  have hQ := S.queryBound_adversaryLog_of_cost hcost attempt hM
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (unpinnedGrammarM P k sys) s₀ s x) hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
        P.bounds.toBounds (S.adversaryLog verifyM (adv (encodeKey k)) attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheck hacc
    rw [hdec] at hk'
    cases hk'
    rw [hks] at hs'
    cases hs'
    have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    show P.batchCheckOf k sys G (batchOf (output out.1).2.2) = true
    rw [hbo]
    exact hchk
  refine le_tightBoundE_zero_of_le
    (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal') le_rfl)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1) :=
    Profile.batchCovered_of_batchCheckOf (hV G0 hG0)
  refine ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot ?_⟩
  have hw' := extractedOneShardFieldValidBytesKM_of_goodValid hma hNp hqn0 s₀ hr hco hkeys hb hb'
    hpre hAcc f hf' hfacc hg
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ := hg.2 f hf' hfacc
  exact extractedFieldValidBytesK_of_oneShard hpre' hhdr1 hw'


/-! ## The `EP1` presets, generated keys -/

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, with the field statement of one shard, at the tight bound**: the
hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field` (agreement
`θ = 77 / 256`), for an adversary with at most `Q` queries and transcript load at most `W` on every
key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks
    hshards1 (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBBalanced_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, with the stage-1 tuple determined by the byte-level log and the
openings, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique`, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight (Key.wireOk_spec hw) hck hks
    hshards1 (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) (by rw [hfri]; decide)
    hnum hkey hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBBalanced_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBBalanced`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed` (the family `extractBytesU` at `θ = 77 / 256` does
not witness the statement of one shard), at the bound of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
                (batchOf (output out.1.2).2.2).preamble
                (extractBytesU k₀ sys (77 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight hw hck hks
    hT hshards1 hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.ultraCompact400KBZk`, with the field statement of one shard, at the tight bound**: the
hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field` (agreement
`θ = 37 / 128`), for an adversary with at most `Q` queries and transcript load at most `W` on every
key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks
    hshards1 (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_ultraCompact400KBZk_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.ultraCompact400KBZk`, with the stage-1 tuple determined by the byte-level log and the
openings, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique`, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight (Key.wireOk_spec hw) hck hks
    hshards1 (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) (by rw [hfri]; decide)
    hnum hkey hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_ultraCompact400KBZk_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.ultraCompact400KBZk`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed` (the family `extractBytesU` at `θ = 37 / 128` does
not witness the statement of one shard), at the bound of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
                (batchOf (output out.1.2).2.2).preamble
                (extractBytesU k₀ sys (37 / 128) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight hw hck hks
    hT hshards1 hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBFast`, with the field statement of one shard, at the tight bound**: the
hypotheses and the event of `verifyBytes_oneShard_knowledge_ep1Fast_keyed_field` (agreement
`θ = 79 / 256`), for an adversary with at most `Q` queries and transcript load at most `W` on every
key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight (Key.wireOk_spec hw) hck hks
    hshards1 (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBFast_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBFast`, with the stage-1 tuple determined by the byte-level log and the
openings, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique`, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight (Key.wireOk_spec hw) hck hks
    hshards1 (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) (by rw [hfri]; decide)
    hnum hkey hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBFast_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl
        (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBFast`, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed` (the family `extractBytesU` at `θ = 79 / 256` does
not witness the statement of one shard), at the bound of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
                (batchOf (output out.1.2).2.2).preamble
                (extractBytesU k₀ sys (79 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight hw hck hks
    hT hshards1 hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-! ## The presets, keys without fixed traces -/

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, with
the field statement of one shard, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_v6_569_noFixed_field` (agreement `θ = 569 / 1024`), for an
adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight hw hck hks hshards1 hma (by omega)
    hnum s₀ fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSys_v6_569_all_sq s₀ sys (emptyTrace sys) P.bounds (by rw [hf]; exact hbl)
        (by rw [hf]; exact hqn) (by rw [hf]; exact hqpow) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf, hbl]; decide)
        (preprocessedIndices_getD_eq_none hnf) (le_max_right _ _) le_rfl
        (by rw [hf]; exact hcpow) (by rw [hf, hqpow]; norm_num) (by norm_num) hadv hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, at
`FriParams.compact400KBBalanced`, with the field statement of one shard, at the tight bound**: the hypotheses and
the event of `verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field` (agreement `θ = 77 / 256`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight hw hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_compact400KBBalanced_all_sq s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide)
        (preprocessedIndices_getD_eq_none hnf) (le_max_right _ _) le_rfl (by norm_num) hadv hadvS
        attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, at
`FriParams.ultraCompact400KBZk`, with the field statement of one shard, at the tight bound**: the hypotheses and
the event of `verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field` (agreement `θ = 37 / 128`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight hw hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_ultraCompact400KBZk_all_sq s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide)
        (preprocessedIndices_getD_eq_none hnf) (le_max_right _ _) le_rfl (by norm_num) hadv hadvS
        attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys without fixed traces, at
`FriParams.compact400KBFast`, with the field statement of one shard, at the tight bound**: the hypotheses and
the event of `verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field` (agreement `θ = 79 / 256`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight hw hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorSysMulti_compact400KBFast_all_sq s₀ sys (emptyTrace sys)
        P.bounds (hf.trans hfri) hadm hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide)
        (preprocessedIndices_getD_eq_none hnf) (le_max_right _ _) le_rfl (by norm_num) hadv hadvS
        attempt

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract
