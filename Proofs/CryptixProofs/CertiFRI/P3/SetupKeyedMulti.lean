import CryptixProofs.CertiFRI.P3.SetupKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField

/-!
# Soundness and knowledge soundness of the variable-arity pinned verifier after an arbitrary setup

The soundness and knowledge theorems of the variable-arity pinned byte-level verifier for keys
generated from fixed traces (`P3/VerifyBytesPinnedMultiKeyed.lean`,
`P3/VerifyBytesPinnedExtractMulti.lean`, `P3/VerifyBytesPinnedExtractMultiField.lean`) as
`KeyedFamilyBound`s: for every byte-level adversary whose runs determine the commitment of its key
(`RootsTo`), at the bound of the keyed theorems with the adversary-side query count `N_T + Q`
replaced by the query bound `M` of the byte-level adversary.

## Results

* `verifyBytesPinnedMulti_keyedFamily_of_ideal`,
  `verifyBytesPinned_soundness_{ep1Balanced,ep1UltraZk}_keyedFamily_checked`: soundness, the
  event that the verifier accepts while the decoded preamble does not satisfy
  `BatchStatementHolds`.
* `verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal`,
  `verifyBytesPinned_knowledge_{ep1Balanced,ep1UltraZk}_keyedFamily_checked{_unique,}`: witness
  predicate `StatementWitness` (balance by `balanceKeyOk`, statement checks on).
* `verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal`,
  `verifyBytesPinned_knowledgeField_{ep1Balanced,ep1UltraZk}_keyedFamily_checked{_unique,}`:
  witness predicate `FieldWitness` (balance in the field).
* `…_keyed_…_of_keyedFamily`: the keyed theorems are the instances at `keyedAdversary`.

With `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge`,
`c = S + 11` and `M₀ = M + (N_T + N)`, the bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`. The `N_T` inside the square is the verifier's computation of the
root, not the key generation's.

`Profile.verifyBytesPinned` rejects every hiding profile: the `ultraCompact400KBZk` theorems are
about the ordinary (non-hiding) proof shape.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteFaithful VerifyBytesPinnedKeyed VerifyBytesPinnedExtract IdealCoords
  TranscriptSim ExtractWords CommitOutputs PinnedWalkMultiChals PinnedWalkMulti
  VerifyBytesPinnedMultiKeyed ChainCoupling VerifyBytesPinnedExtractMulti
open Polynomial

/-! ## Soundness -/

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` with variable arity for every
adversary that determines the commitment of its key, from the ideal-model bound.** Under the
hypotheses of `verifyBytesPinnedMulti_keyed_of_ideal`: the probability that `verifyBytesPinnedOf`
accepts the key `keyWith k₀ (key k)` with the adversary's output, against an oracle agreeing with
the final log, while the decoded preamble does not satisfy `BatchStatementHolds` for `T`, is at
most the keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinnedMulti_keyedFamily_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
                BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                  (attempt out.1).2 ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.batch.preamble)
                  (attempt out.1).2.batch.preamble.messages = true ∧
                ¬ BatchStatementHolds starkModel sys T P.bounds (attempt out.1).2.batch.preamble)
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ BatchStatementHolds starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSqM (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let E : Digest × PinnedBatch → Prop := fun a =>
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧ ¬ BatchStatementHolds starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM B attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHolds starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hrt := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hrt hacc
    refine ⟨hf, ?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) M)
  let cont : K × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((K × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith B
    hadvK attempt E (fun a => BatchCoveredPinned (sys.withFixedCommit a.1) P.bounds.toBounds a.2 ∧
      E a)
    (fun G a h hE => by
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredPinned_of_pinnedBatchCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversary verifyM B attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` at the `EP1` preset
`FriParams.compact400KBBalanced` for every adversary that determines the commitment of its key**
(`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`), under the hypotheses of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`: the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's output while the
decoded preamble does not satisfy `BatchStatementHolds` for `T` is at most the keyed bound with
`N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ BatchStatementHolds starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyedFamily_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_compact400KBBalanced_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` at the FRI parameters of the `EP1`
preset `FriParams.ultraCompact400KBZk` for every adversary that determines the commitment of its
key** (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to `8`), under the
hypotheses of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`; otherwise as
`verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ BatchStatementHolds starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_keyedFamily_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixed_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds (hf.trans hfri) hadm
        hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-! ## Knowledge soundness, balance by the key check -/

/-- **Knowledge soundness of `Profile.verifyBytesPinned` with variable arity for every adversary
that determines the commitment of its key, from the field-level bound of `GoodValid`.** Under the
hypotheses of `verifyBytesPinnedMulti_knowledge_keyed_of_ideal`: the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's output while the
family extracted at agreement `θ` from the final log (`ExtractedValidBytes`) is not valid is at
most the keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytes k₀ sys T P.bounds θ l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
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
  obtain ⟨hqn0, hideal⟩ := hideal hf
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.batch.preamble) a.2.batch.preamble.messages =
      true ∧ ¬ ExtractedValidBytes k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (K × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (K × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((K × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attemptL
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
      (pinnedGrammarFamM P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversaryLog verifyM B attempt) attemptL := rfl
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
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness of `Profile.verifyBytesPinned` at the `EP1` preset
`FriParams.compact400KBBalanced` for every adversary that determines the commitment of its key**,
under the hypotheses of `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique`: the
probability that `verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's
output while the family extracted at `θ = 77 / 256` from the final log (`ExtractedValidBytes`) is
not valid is at most the keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytes k₀ sys T P.bounds (77 / 256) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixed_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri) hadm
          hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` at the `EP1` preset
`FriParams.compact400KBBalanced` for every adversary that determines the commitment of its key**,
with the witness predicate `StatementWitness` of the family `extractBytes` extracts at
`θ = 77 / 256`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ StatementWitness starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble
            (extractBytes k₀ sys (77 / 256) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk` for every adversary that determines the commitment of its key**,
non-hiding proof shape, under the hypotheses of
`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique`: the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's output while the
family extracted at `θ = 37 / 128` from the final log (`ExtractedValidBytes`) is not valid is at
most the keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytes k₀ sys T P.bounds (37 / 128) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk hstmt s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixed_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri) hadm
          hpinOk hmainOk hkey hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk` for every adversary that determines the commitment of its key**,
non-hiding proof shape, with the witness predicate `StatementWitness` of the family
`extractBytes` extracts at `θ = 37 / 128`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked {P : Profile} {k₀ : Key}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ StatementWitness starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble
            (extractBytes k₀ sys (37 / 128) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-! ## Knowledge soundness, balance in the field -/

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` with variable
arity for every adversary that determines the commitment of its key, from the field-level bound of
`GoodValidField`.** Under the hypotheses of `verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal`:
the probability that `verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the
adversary's output while the family extracted at agreement `θ` from the final log
(`ExtractedValidBytesField`) is not valid is at most the keyed bound with `N_T + Q` replaced by the
adversary's query bound `M`. -/
theorem verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytesField k₀ sys T P.bounds θ l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  have hdec := decodeKey_keyWith hw hck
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
  obtain ⟨hqn0, hideal⟩ := hideal hf
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  let E : Log ByteAns → Digest × PinnedBatch → Prop := fun l a =>
    ¬ ExtractedValidBytesField k₀ sys T P.bounds θ l a.1 a.2
  let attemptL : (K × A) × Log ByteAns → Digest × PinnedBatch := fun p => attempt p.1
  let cont : (K × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        (((K × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attemptL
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
      (pinnedGrammarFamM P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal' := hideal hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversaryLog verifyM B attempt) attemptL := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
      (rootIs_of_byteExperiment hroot hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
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
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` at the `EP1`
preset `FriParams.compact400KBBalanced` for every adversary that determines the commitment of its
key**, under the hypotheses of `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique`
(neither the integer balance check of the key nor the statement checks of the profile): the
probability that `verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's
output while the family extracted at `θ = 77 / 256` from the final log
(`ExtractedValidBytesField`) is not valid is at most the keyed bound with `N_T + Q` replaced by the
adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytesField k₀ sys T P.bounds (77 / 256) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.compact400KBBalanced]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixedField_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri)
          hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` at the `EP1`
preset `FriParams.compact400KBBalanced` for every adversary that determines the commitment of its
key**, with the witness predicate `FieldWitness` of the family `extractBytes` extracts at
`θ = 77 / 256`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ FieldWitness starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble
            (extractBytes k₀ sys (77 / 256) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` at the FRI
parameters of the `EP1` preset `FriParams.ultraCompact400KBZk` for every adversary that determines
the commitment of its key**, non-hiding proof shape, under the hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique`: the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's output while the
family extracted at `θ = 37 / 128` from the final log (`ExtractedValidBytesField`) is not valid is
at most the keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytesField k₀ sys T P.bounds (37 / 128) l d (pinnedBatchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk s₀
    fun hf => ⟨by rw [hf, hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega,
      fun hadv hadvS attempt =>
        knowledge_pinnedFixedField_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri)
          hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` at the FRI
parameters of the `EP1` preset `FriParams.ultraCompact400KBZk` for every adversary that determines
the commitment of its key**, non-hiding proof shape, with the witness predicate `FieldWitness` of
the family `extractBytes` extracts at `θ = 37 / 128`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, pinnedBatchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ FieldWitness starkModel sys T P.bounds (pinnedBatchOf st.2.2).batch.preamble
            (extractBytes k₀ sys (37 / 128) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-! ## The keyed theorems are the instances at `keyedAdversary` -/

theorem verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
                BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                  (attempt out.1).2 ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.batch.preamble)
                  (attempt out.1).2.batch.preamble.messages = true ∧
                ¬ BatchStatementHolds starkModel sys T P.bounds (attempt out.1).2.batch.preamble)
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    type_of% (verifyBytesPinnedMulti_keyed_of_ideal hw hck hks hma hadm hpinOk hmainOk hstmt s₀
      hideal) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinnedMulti_keyedFamily_of_ideal hw hck hks hma hadm
    hpinOk hmainOk hstmt s₀ hideal
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_ep1Balanced_keyed_checked hw hck hks hT hfri hadm
      hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked hw hck
    hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_ep1UltraZk_keyed_checked hw hck hks hT hfri hadm
      hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked hw hck
    hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily {P : Profile} {k₀ : Key}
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
    type_of% (verifyBytesPinnedMulti_knowledge_keyed_of_ideal hw hck hks hma hadm hpinOk hmainOk
      hstmt s₀ hideal) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal hw hck hks hma
    hadm hpinOk hmainOk hstmt s₀ hideal
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique hw hck hks hT hfri
      hadm hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledge_ep1Balanced_keyed_checked hw hck hks hT hfri
      hadm hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique hw hck hks hT hfri
      hadm hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked hw hck hks hT hfri
      hadm hpinOk hmainOk hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked hw
    hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L₀ : ℕ} {θ : ℝ}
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
    type_of% (verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal hw hck hks hma hadm hpinOk
      hmainOk s₀ hideal) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal hw hck hks
    hma hadm hpinOk hmainOk s₀ hideal
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique hw hck hks hT
      hfri hadm hpinOk hmainOk s₀) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique hw hck hks hT hfri
      hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked hw hck hks hT
      hfri hadm hpinOk hmainOk s₀) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked hw hck hks hT hfri
      hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique hw hck hks hT
      hfri hadm hpinOk hmainOk s₀) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique hw hck hks hT hfri
      hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked hw hck hks hT
      hfri hadm hpinOk hmainOk s₀) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked hw hck hks hT hfri
      hadm hpinOk hmainOk s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

end Cryptix.CertiFRI.P3.SetupKeyed
