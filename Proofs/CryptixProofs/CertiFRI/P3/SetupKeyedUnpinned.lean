import CryptixProofs.CertiFRI.P3.SetupKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtract
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyedField

/-!
# Soundness and knowledge soundness of the one-shard verifier after an arbitrary setup

The soundness and knowledge theorems of the one-shard byte-level verifier without stage-1 pinning
at `v6` for keys generated from fixed traces (`P3/VerifyBytesUnpinnedKeyed.lean`,
`P3/VerifyBytesUnpinnedKeyedField.lean`, `P3/VerifyBytesUnpinnedExtract.lean`) as
`KeyedFamilyBound`s: for every byte-level adversary whose runs determine the commitment of its key
(`RootsTo`), at the bound of the keyed theorems with the adversary-side query count `N_T + Q`
replaced by the query bound `M` of the byte-level adversary.

## Results

* `verifyBytes_oneShard_soundness_v6_569_keyedFamily`: the event that the decoded preamble does
  not satisfy `OneShardStatementHolds` (integer balance, key check and statement checks on).
* `verifyBytes_oneShard_soundness_v6_569_keyedFamily_field`: `OneShardStatementHoldsField`
  (balance in the field, no key check, no statement checks).
* `verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field`,
  `verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain`: for keys whose constraints pass
  `Admissible.constraintsPlainOk`, `OneShardStatementHoldsFieldPlain` and
  `OneShardStatementHoldsPlain`.
* `verifyBytes_oneShard_knowledge_v6_569_keyedFamily{_unique,}`: the extraction
  `extractBytesU` from the final log is valid (`ExtractedValidBytesU`), resp. witnesses the
  statement of one shard (`StatementWitness` at `oneShardBounds`).
* `verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field`: the extraction is valid with balance
  in the field (`ExtractedFieldValidBytesU`).
* `…_keyed…_of_keyedFamily`: the keyed theorems are the instances at `keyedAdversary`.

With `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`, `SQ = shardQueriesPrunedSponge`,
`c = 12` and `M₀ = M + (N_T + N)`, the soundness bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`; the knowledge bound has the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `1 / 2 ^ 128` in its first term. The `N_T` inside
the square is the verifier's computation of the root, not the key generation's, and does not grow
with the setup.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk VerifyBytesPinnedKeyed
  VerifyBytesUnpinnedKeyed IdealCoords TranscriptSim ExtractWords CommitOutputs UnpinnedWalkChals
  ChainCoupling VerifyBytesPinnedExtract VerifyBytesUnpinnedExtract
open Polynomial

/-- The number of field slots of the transcript simulator, `max 32 (fslotsBound sys 3)`, is
positive. -/
private theorem neZero_max32 (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩

attribute [local instance] neZero_max32

/-! ## Soundness -/

/-- **Random-oracle soundness of the one-shard byte-level verifier for every adversary that
determines the commitment of its key**, under the hypotheses of
`verifyBytes_oneShard_soundness_v6_569_keyed`: the probability that `verifyBytesOf` accepts the
key `keyWith k₀ (key k)` with the adversary's output, against an oracle agreeing with the final
log, while the decoded preamble does not satisfy `OneShardStatementHolds` for `T`, is at most the
keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyedFamily {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ OneShardStatementHolds starkModel sys T P.bounds (batchOf st.2.2).preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedBatchTranscriptSimulationSq (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  let attempt : K × A → Digest × Batch := fun p => (key p.1, batchOf (output p.2).2.2)
  let E : Digest × Batch → Prop := fun a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ OneShardStatementHolds starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM B attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHolds starkModel sys T P.bounds
          (batchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hrt := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys hrt hacc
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
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have htwo : sys.maxLogDegree + 2 ≤ 31 := by
    rw [Key.toSystem_maxLogDegree hks, hbl']; decide
  let cont : K × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((K × A) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith B
    hadvK attempt E (fun a => BatchCoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
      exact ⟨Profile.batchCovered_of_batchCheckOf h.2, hE⟩) cont hcont
  have hideal := soundness_tensorFixed_v6_569_checked_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hkey hT hshards1 htwo (le_max_right _ _) le_rfl hcpow' (by rw [hqpow']; norm_num)
    (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversary verifyM B attempt) attempt :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of the one-shard byte-level verifier with lookup balance in the
field, for every adversary that determines the commitment of its key**, under the hypotheses of
`verifyBytes_oneShard_soundness_v6_569_keyed_field`: the probability that `verifyBytesOf` accepts
the key `keyWith k₀ (key k)` with the adversary's output, against an oracle agreeing with the
final log, while the decoded preamble does not satisfy `OneShardStatementHoldsField` for `T`, is
at most the keyed bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyedFamily_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ OneShardStatementHoldsField starkModel sys T P.bounds (batchOf st.2.2).preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedBatchTranscriptSimulationSq (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  let attempt : K × A → Digest × Batch := fun p => (key p.1, batchOf (output p.2).2.2)
  let E : Digest × Batch → Prop := fun a =>
    ¬ OneShardStatementHoldsField starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM B attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHoldsField starkModel sys T P.bounds
          (batchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hrt := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, -⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys hrt hacc
    refine ⟨hf, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    rw [add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg c (NT + N) M)
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have htwo : sys.maxLogDegree + 2 ≤ 31 := by
    rw [Key.toSystem_maxLogDegree hks, hbl']; decide
  let cont : K × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((K × A) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith B
    hadvK attempt E (fun a => BatchCoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
      exact ⟨Profile.batchCovered_of_batchCheckOf h.2, hE⟩) cont hcont
  have hideal := soundness_tensorFixedField_v6_569_checked_sq s₀ sys T P.bounds hbl' hqn' hqpow'
    hadm hnum hT hshards1 htwo (le_max_right _ _) le_rfl hcpow' (by rw [hqpow']; norm_num)
    (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversary verifyM B attempt) attempt :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of the one-shard byte-level verifier with every constraint enforced
on every row and lookup balance in the field, for every adversary that determines the commitment
of its key**, for a template key whose constraints pass `Admissible.constraintsPlainOk`: the event
is that an accepted batch fails `OneShardStatementHoldsFieldPlain`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds (batchOf st.2.2).preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_keyedFamily_field hw
    hck hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, hbound.mono (fun _ _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
    OneShardStatementHoldsField.plain hS hplainC hT (heights_of_verifyBytesOf hma hdec hsys hG.2))⟩)
    fun _ => le_rfl⟩

/-- **Random-oracle soundness of the one-shard byte-level verifier with every constraint enforced
on every row and integer lookup balance, for every adversary that determines the commitment of
its key**, for a template key whose constraints pass `Admissible.constraintsPlainOk`: the event is
that an accepted batch fails `OneShardStatementHoldsPlain`. -/
theorem verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ OneShardStatementHoldsPlain starkModel sys T P.bounds (batchOf st.2.2).preamble)
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_keyedFamily hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, hbound.mono (fun _ _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
    OneShardStatementHolds.plain hS hplainC hT (heights_of_verifyBytesOf hma hdec hsys hG.2))⟩)
    fun _ => le_rfl⟩

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of the one-shard byte-level verifier for every adversary that determines
the commitment of its key, with the stage-1 tuple determined by the byte-level log and the
openings**, under the hypotheses of `verifyBytes_oneShard_knowledge_v6_569_keyed_unique`: the
probability that `verifyBytesOf` accepts the key `keyWith k₀ (key k)` with the adversary's output
while the extraction from the final log (`ExtractedValidBytesU`) is not valid is at most the keyed
bound with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedValidBytesU k₀ sys T P.bounds (569 / 1024) l d (batchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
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
  let attempt : K × A → Digest × Batch := fun p => (key p.1, batchOf (output p.2).2.2)
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSound P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ ExtractedValidBytesU k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (K × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (K × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((K × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attemptL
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
      (unpinnedGrammarFam binaryTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_tensorFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hT hshards1 (by rw [Key.toSystem_maxLogDegree hks, hbl']; decide) (le_max_right _ _)
    le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM B attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM B attempt) attemptL :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
        (rootIs_of_byteExperiment hroot hout G hG) hacc
    refine ⟨?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
      exact h
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal)
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hst, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedValidBytesU_of_goodValid hma hNp hqn0
    hkey s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg hst)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier for every adversary that determines
the commitment of its key**, with the witness predicate `StatementWitness` at `oneShardBounds` of
the family `extractBytesU` extracts from the final log, the commitment `key k` and the proof
bytes. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyedFamily {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
            (batchOf st.2.2).preamble (extractBytesU k₀ sys (569 / 1024) l d st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, h.mono (fun _ _ _ ⟨hacc, hnot⟩ => ⟨hacc, fun hv' => hnot hv'.1⟩)
    fun _ => le_rfl⟩

/-- **Knowledge soundness of the one-shard byte-level verifier with balance in the field, for
every adversary that determines the commitment of its key**, under the hypotheses of
`verifyBytes_oneShard_knowledge_v6_569_keyed_field`: the probability that `verifyBytesOf` accepts
the key `keyWith k₀ (key k)` with the adversary's output while the extraction from the final log
is not valid with balance in the field (`ExtractedFieldValidBytesU`) is at most the keyed bound
with `N_T + Q` replaced by the adversary's query bound `M`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      KeyedFamilyBound sys T verifyM
        (fun d (st : ByteArray × ByteArray × ByteArray) => (d, batchOf st.2.2))
        (fun d st l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true) ∧
          ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (569 / 1024) l d (batchOf st.2.2))
        fun M =>
          ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
                (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulBatch P k₀ sys T
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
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
  let attempt : K × A → Digest × Batch := fun p => (key p.1, batchOf (output p.2).2.2)
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀
    (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes)
    (fun f a => tensorFixedAccepts s₀ starkModel sys T f a)
    (FixedAcceptsBatch P k₀ sys T)
    (fixedBatchSound P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀)
  let E : Log ByteAns → Digest × Batch → Prop := fun l a =>
    ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (569 / 1024) l a.1 a.2
  let attemptL : (K × A) × Log ByteAns → Digest × Batch := fun p => attempt p.1
  let cont : (K × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)
        64) (((K × A) × Log ByteAns) × Bool) := fun a =>
    batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds (.pure a) attemptL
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
      (unpinnedGrammarFam binaryTail P k₀ sys) s₀ s x) hv.queryBound hadvK attempt
  have hideal := knowledge_tensorFixed_v6_569_all_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hnum hT hshards1 (by rw [Key.toSystem_maxLogDegree hks, hbl']; decide) (le_max_right _ _)
    le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num) hQ hQs attemptL
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversaryLog verifyM B attempt).bind cont =
      batchExperimentTensorFixed s₀ starkModel sys T P.bounds.toBounds
        (S.adversaryLog verifyM B attempt) attemptL :=
    bind_batchExperimentTensorFixed s₀ sys T _ _ attemptL
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨hchk, -⟩ := fixedBatchCheckOf_of_verifyBytesOf P k₀ sys T hdec hsys
      (rootIs_of_byteExperiment hroot hout G hG) hacc
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  refine (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans hideal)
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  obtain ⟨⟨f, hf', hfacc⟩, s, l2, L, hr, hco, hkeys, hb, hb', hpre, hAcc, hV, hnot⟩ := hE
  have hcov : BatchCoveredPruned P.bounds.toBounds (attemptL out.1).2 := by
    obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
    have h := hV G0 hG0
    simp only [fixedBatchCheckOf, Bool.and_eq_true] at h
    exact Profile.batchCovered_of_batchCheckOf h.2
  exact ⟨⟨f, hf', hfacc⟩, hcov, fun hg => hnot (extractedFieldValidBytesU_of_goodValid hma hNp
    hqn0 s₀ hr hco hkeys hb hb' hpre hAcc f hf' hfacc hg)⟩

/-! ## The keyed theorems are the instances at `keyedAdversary` -/

theorem verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily {P : Profile} {k₀ : Key}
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
    type_of% (verifyBytes_oneShard_soundness_v6_569_keyed hw hck hks hT hshards1 hma hbl hqn
      hqpow hcpow hadm hnum hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_soundness_v6_569_keyedFamily hw hck hks hT
    hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    type_of% (verifyBytes_oneShard_soundness_v6_569_keyed_field hw hck hks hT hshards1 hma hbl
      hqn hqpow hcpow hadm hnum s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_soundness_v6_569_keyedFamily_field hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytes_oneShard_soundness_v6_569_keyed_plain_field hw hck hks hT hshards1 hma
      hbl hqn hqpow hcpow hadm hnum hplainC s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field hw hck
    hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytes_oneShard_soundness_v6_569_keyed_plain hw hck hks hT hshards1 hma hbl
      hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytes_oneShard_knowledge_v6_569_keyed_unique hw hck hks hT hshards1 hma hbl
      hqn hqpow hcpow hadm hnum hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytes_oneShard_knowledge_v6_569_keyed hw hck hks hT hshards1 hma hbl
      hqn hqpow hcpow hadm hnum hkey hstmt s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_v6_569_keyedFamily hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

theorem verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    type_of% (verifyBytes_oneShard_knowledge_v6_569_keyed_field hw hck hks hT hshards1 hma hbl
      hqn hqpow hcpow hadm hnum s₀) := by
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field hw hck hks
    hT hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => h.keyed k₀ adv hadv output⟩

end Cryptix.CertiFRI.P3.SetupKeyed
