import CryptixProofs.CertiFRI.P3.SetupKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBinField

/-!
# Knowledge soundness of the binary pinned verifier after an arbitrary setup

The knowledge theorems of the binary pinned byte-level verifier at `v6` for keys generated from
fixed traces (`P3/VerifyBytesPinnedExtractKeyed.lean`, `P3/VerifyBytesPinnedExtractBinField.lean`)
as `KeyedFamilyBound`s: for every byte-level adversary whose runs determine the commitment of its
key (`RootsTo`), at the bound of the keyed theorems with the adversary-side query count
`N_T + Q` replaced by the query bound `M` of the byte-level adversary.

## Results

* `verifyBytesPinned_knowledge_v6_569_keyedFamily_checked{_unique,}`: witness predicate
  `StatementWitness` (balance by `balanceKeyOk`, statement checks on).
* `verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked{_unique,}`: witness predicate
  `FieldWitness` (balance in the field).
* `…_setup_checked_unique`: after an arbitrary setup with at most `N_S` queries, at
  `M = N_T + (N_S + Q)`.
* `verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique`: after the key generation for
  other fixed traces `T'`, at `M = N_T + (N_T' + Q)`.
* `…_keyed_checked{_unique,}_of_keyedFamily`: the keyed theorems are the instances at
  `keyedAdversary`.

With `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge`,
`c = S + 11` and `M₀ = M + (N_T + N)`, the bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`. The `N_T` inside the square is the verifier's computation of the
root, not the key generation's, and does not grow with the setup.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed VerifyBytesPinnedExtract IdealCoords
  TranscriptSim ExtractWords CommitOutputs PinnedWalkChals PinnedWalkFamily ChainCoupling
  VerifyBytesPinnedExtractMulti VerifyBytesPinnedExtractField
open Polynomial

/-! ## Balance by the key check -/

/-- **Knowledge soundness of the binary pinned byte-level verifier for every adversary that
determines the commitment of its key**, under the hypotheses of
`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique`: the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's output while the
family extracted from the final log (`ExtractedValidBytes`) is not valid is at most the keyed
bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytes k₀ sys T P.bounds (569 / 1024) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (rootIs_of_byteExperiment hroot hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) M)
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFam P k₀ sys) s₀ (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSound P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧ ¬ ExtractedValidBytes k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (K × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (K × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((K × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith B hadvK attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound hadvK attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (pinnedGrammarFam P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_pinnedFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hkey hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs
    attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversaryLog verifyM B attempt) attemptL :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        (rootIs_of_byteExperiment hroot hout G hG) hacc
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
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness of the binary pinned byte-level verifier for every adversary that
determines the commitment of its key**, with the witness predicate `StatementWitness` of the
family `extractBytes` extracts. -/
theorem verifyBytesPinned_knowledge_v6_569_keyedFamily_checked {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ StatementWitness starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble
            (extractBytes k₀ sys (569 / 1024) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-! ## Balance in the field -/

/-- `verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_uniqueWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulWith (qlog := qlog) P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) P k₀ sys T hdec hsys
        (rootIs_of_byteExperiment hroot hout G hG) hacc).2.1
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) M)
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hqn0 : 0 < sys.fri.numQueries := by omega
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFam P k₀ sys) s₀ (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes)
    (fun f a => pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f a)
    (FixedAcceptsWith qlog P k₀ sys T)
      (fixedSoundWith (qlog := qlog) P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (K × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (K × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((K × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attemptL
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss_log S hv hfaith B hadvK attempt E cont hcont
  have hQ := S.queryBound_adversaryLog hv.queryBound hadvK attempt
  have hQs := S.queryBoundOn_adversaryLog (P := IsSqueezeQ)
    (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
      (pinnedGrammarFam P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_pinnedFixedField_v6_569_all_sqWith (qlog := qlog) s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs
    attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversaryLog verifyM B attempt) attemptL :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) P k₀ sys T hdec hsys
      (rootIs_of_byteExperiment hroot hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
    have hfacc' := hfacc
    rw [hma] at hfacc'
    have hcov : BatchCoveredPinned (sys.withFixedCommit (attemptL out.1).1) P.bounds.toBounds
        (attemptL out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOfWith, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog) h.2
    refine ⟨⟨f, hf', hfacc'⟩, hcov, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesField_of_goodValidFieldWith (qlog := qlog) hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys
      hb hb' hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
every adversary that determines the commitment of its key**, under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`: the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's output while the
family extracted from the final log (`ExtractedValidBytesField`) is not valid is at most the keyed
bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_uniqueWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (s₀ := s₀) ..

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
every adversary that determines the commitment of its key**, with the witness predicate
`FieldWitness` of the family `extractBytes` extracts. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ FieldWitness starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble
            (extractBytes k₀ sys (569 / 1024) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-! ## After a setup -/

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier after
an arbitrary setup.** Under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`: for every setup computation with
at most `NS` queries and every adversary with at most `Q` queries on the setup's output and the
bytes of every key, in the experiment that runs the setup, generates the key from `T` by oracle
queries, runs the adversary and then the byte-level check, the probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output, against an oracle
agreeing with the final log, while the family extracted from the final log is not valid
(`ExtractedValidBytesField`), is at most the keyed bound at `NS + Q` adversary queries. -/
theorem verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (S A : Type) (setup : OracleComp ByteAns S) (NS : ℕ), setup.QueryBound NS →
      ∀ (adv : S → ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ s vk, (adv s vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1.2)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l out.1.1.2
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (setupKeyedAdversary setup k₀ sys T adv)
              fun p => (p.1.2, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + (NS + Q)) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + (NS + Q)) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + (NS + Q)) + (NT + N) : ℕ) : ℝ) *
                    (((NT + (NS + Q)) + (NT + N) : ℕ) - 1) +
                  ((NT + (NS + Q)) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + (NS + Q)) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + (NS + Q)) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun S A setup NS hS adv Q hadv output => h.setup k₀ hS adv hadv output⟩

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
the second of two generated keys.** Under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique` for the template `k₀`, the system
`sys` and the fixed traces `T`: for every other system `sys'` with fixed traces `T'` and every
adversary with at most `Q` queries on the bytes of every key, in the experiment that generates the
root of `T'`, then the key from `T`, runs the adversary on the second key's bytes and then the
byte-level check on the second key, the probability that `verifyBytesPinnedOf` accepts the second
key with the adversary's output, against an oracle agreeing with the final log, while the family
extracted from the final log is not valid (`ExtractedValidBytesField`), is at most the keyed bound
at `N_T' + Q` adversary queries, `N_T' = fixedRootQueries starkModel sys' T'`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let NT' := fixedRootQueries starkModel sys' T'
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ r.1.1.2)) (output r.1.2).1
                  (output r.1.2).2.1 (output r.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l r.1.1.2
                (pinnedBatchOf (output r.1.2).2.2))
            (byteExperiment verifyM
              (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T))
                fun k => adv (encodeKey (keyWith k₀ k.2)))
              fun p => (p.1.2, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + (NT' + Q)) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + (NT' + Q)) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + (NT' + Q)) + (NT + N) : ℕ) : ℝ) *
                    (((NT + (NT' + Q)) + (NT + N) : ℕ) - 1) +
                  ((NT + (NT' + Q)) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + (NT' + Q)) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + (NT' + Q)) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT NT' SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.twoKey k₀ sys' T' adv hadv output⟩

/-! ## The keyed theorems are the instances at `keyedAdversary` -/

theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledge_v6_569_keyed_checked_unique hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledge_v6_569_keyed_checked hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyedFamily_checked hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique hw hck hks hT hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_v6_569_keyed_checked hw hck hks hT hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

end Cryptix.CertiFRI.P3.SetupKeyed
