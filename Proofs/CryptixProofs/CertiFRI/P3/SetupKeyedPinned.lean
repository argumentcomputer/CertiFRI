import CryptixProofs.CertiFRI.P3.SetupKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseKeyed

/-!
# Soundness of the binary pinned verifier after an arbitrary setup

The soundness theorems of the binary pinned byte-level verifier at `v6` for keys generated from
fixed traces (`P3/VerifyBytesPinnedKeyed.lean`, `…KeyedChecked`, `…KeyedPlain`, `…KeyedField`,
`…BaseKeyed`) as `KeyedFamilyBound`s: for every byte-level adversary whose runs determine the
commitment of its key (`RootsTo`), at the bound of the keyed theorems with the adversary-side
query count `N_T + Q` replaced by the query bound `M` of the byte-level adversary.

## The statement

`PinnedFamilySound P k₀ sys T Pred`: there is a computation of the byte-level check
`fixedCheckOf P k₀ sys T` with at most `N_T + N` queries such that, for every adversary `B` with at
most `M` queries whose runs determine the commitment `key k` of its key, the probability that
`verifyBytesPinnedOf` accepts the key `keyWith k₀ (key k)` with the adversary's claims, messages
and proof, against an oracle agreeing with the final log, while the decoded preamble fails
`Pred`, is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`SQ = S · shardQueriesPinnedSponge`, `c = S + 11` and `M₀ = M + (N_T + N)`.

`PinnedFamilySound.keyed` is the keyed form (`M = N_T + Q`), `PinnedFamilySound.setup` the form
after an arbitrary setup with at most `N_S` queries (`M = N_T + (N_S + Q)`).

## Results

`verifyBytesPinned_soundness_v6_569_keyedFamily{,_checked,_plain}` (`BatchStatementHolds`,
`…Plain`), `…_keyedFamily{,_checked,_plain}_field` (`BatchStatementHoldsField`, `…FieldPlain`),
`…_keyedFamily{,_checked,_plain}_field_base` and `…_keyedFamily{,_checked,_plain}_base` (the
base-field statements), each with `…_of_keyedFamily`, the keyed theorem as its instance.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed

/-- **Soundness of the binary pinned byte-level verifier for every adversary that determines the
commitment of its key**, on the event that the decoded preamble of an accepted batch fails
`Pred`. -/
def PinnedFamilySound (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (Pred : BatchPreamble Goldilocks Digest → Prop) : Prop :=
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
        ¬ Pred (pinnedBatchOf st.2.2).batch.preamble)
      fun M =>
        ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
          3 * ((c * (M + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
          (((M + (NT + N) : ℕ) : ℝ) * ((M + (NT + N) : ℕ) - 1) + (M + (NT + N) : ℕ)) /
              2 ^ 256 +
            1 / 2 ^ 256 * ((c * (M + (NT + N)) : ℕ) : ℝ) *
              (((c * (M + (NT + N)) : ℕ) : ℝ) + 1) / 2

namespace PinnedFamilySound

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
  {Pred : BatchPreamble Goldilocks Digest → Prop}

/-- Weakening the predicate, on accepted batches. -/
theorem mono (h : PinnedFamilySound P k₀ sys T Pred)
    {Pred' : BatchPreamble Goldilocks Digest → Prop}
    (hP : ∀ (d : Digest) (st : ByteArray × ByteArray × ByteArray) (G : DomainSep.KeyedInput → Digest),
      P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true →
      Pred (pinnedBatchOf st.2.2).batch.preamble → Pred' (pinnedBatchOf st.2.2).batch.preamble) :
    PinnedFamilySound P k₀ sys T Pred' := by
  unfold PinnedFamilySound at h ⊢
  obtain ⟨verifyM, hv, hb⟩ := h
  exact ⟨verifyM, hv, hb.mono (fun d st _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun G hG =>
    hP d st G hG.2 hS)⟩) fun _ => le_rfl⟩

/-- **The keyed form**: the statement of the keyed soundness theorems. -/
theorem keyed (h : PinnedFamilySound P k₀ sys T Pred) :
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
              ¬ Pred (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hv, hb⟩ := h
  exact ⟨verifyM, hv, fun A adv Q hadv output => hb.keyed k₀ adv hadv output⟩

/-- **After an arbitrary setup**: a setup with at most `NS` queries, then the key generation from
`T`, then the adversary on the setup's output and the key's bytes, at `NS + Q` adversary
queries. -/
theorem setup (h : PinnedFamilySound P k₀ sys T Pred) :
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
              ¬ Pred (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (setupKeyedAdversary setup k₀ sys T adv)
              fun p => (p.1.2, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + (NS + Q)) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + (NS + Q)) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + (NS + Q)) + (NT + N) : ℕ) : ℝ) *
                    (((NT + (NS + Q)) + (NT + N) : ℕ) - 1) +
                  ((NT + (NS + Q)) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + (NS + Q)) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + (NS + Q)) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hv, hb⟩ := h
  exact ⟨verifyM, hv, fun S A setup NS hS adv Q hadv output => hb.setup k₀ hS adv hadv output⟩

end PinnedFamilySound

/-! ## Balance by the key check -/

/-- **Soundness of the binary pinned byte-level verifier for every adversary that determines the
commitment of its key**, under the hypotheses of `verifyBytesPinned_soundness_v6_569_keyed`, on
the event that the decoded preamble of an accepted batch fails `BatchStatementHolds`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHolds starkModel sys T P.bounds) := by
  unfold PinnedFamilySound
  intro N NT SQ c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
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
    have hroot := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, expected, msgs, -, -, hcl, hml, hadmit⟩ :=
      fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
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
  let cont : K × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((K × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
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
  have hideal := soundness_pinnedFixed_v6_569_checked_sq s₀ sys T P.bounds hbl' hqn' hqpow' hadm
    hpinOk hmainOk hkey hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM B attempt) attempt :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem verifyBytesPinned_soundness_v6_569_keyedFamily_checked {P : Profile} {k₀ : Key}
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
    PinnedFamilySound P k₀ sys T (BatchStatementHolds starkModel sys T P.bounds) :=
  verifyBytesPinned_soundness_v6_569_keyedFamily (Key.wireOk_spec hw) hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀

/-- On the event that an accepted batch fails `BatchStatementHoldsPlain`, for a template whose
constraints pass `Admissible.constraintsPlainOk`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_plain {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsPlain starkModel sys T P.bounds) := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_checked hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk hkey hstmt s₀).mono fun _ _ _ hG hS =>
      BatchStatementHolds.plain hS hplainC hT (heights_of_verifyBytesPinnedOf hdec hsys hG)

/-! ## Balance in the field -/

/-- On the event that an accepted batch fails `BatchStatementHoldsField`, under the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_field`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsField starkModel sys T P.bounds) := by
  unfold PinnedFamilySound
  intro N NT SQ c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let E : Digest × PinnedBatch → Prop := fun a =>
    ¬ BatchStatementHoldsField starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM B attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHoldsField starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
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
  let cont : K × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((K × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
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
  have hideal := soundness_pinnedFixedField_v6_569_checked_sq s₀ sys T P.bounds hbl' hqn' hqpow'
    hadm hpinOk hmainOk hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM B attempt) attempt :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsField starkModel sys T P.bounds) :=
  verifyBytesPinned_soundness_v6_569_keyedFamily_field (Key.wireOk_spec hw) hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk s₀

/-- On the event that an accepted batch fails `BatchStatementHoldsFieldPlain`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_plain_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsFieldPlain starkModel sys T P.bounds) := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk s₀).mono fun _ _ _ hG hS =>
      BatchStatementHoldsField.plain hS hplainC hT (heights_of_verifyBytesPinnedOf hdec hsys hG)

/-! ## Base-field statements -/

/-- On the event that an accepted batch fails `BatchStatementHoldsFieldBase`, under the
hypotheses of `verifyBytesPinned_soundness_v6_569_keyed_field_base`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsFieldBase starkModel sys T P.bounds) := by
  unfold PinnedFamilySound
  intro N NT SQ c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, ?_⟩
  intro K A key B M hadvK hroot output
  beta_reduce
  let attempt : K × A → Digest × PinnedBatch := fun p => (key p.1, pinnedBatchOf (output p.2).2.2)
  let E : Digest × PinnedBatch → Prop := fun a =>
    ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM B attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key out.1.1))) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := rootIs_of_byteExperiment hroot hout G hG
    obtain ⟨hchk, hf, -⟩ := fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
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
  let cont : K × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((K × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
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
  have hideal := soundness_pinnedFixedFieldBase_v6_569_checked_sq s₀ sys T P.bounds hbl' hqn' hqpow'
    hadm hpinOk hmainOk hT le_rfl le_rfl hcpow' (by rw [hqpow']; norm_num) (by norm_num)
    (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM B attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM B attempt) attempt :=
    bind_batchExperimentPinnedFixed s₀ sys T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (M + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field_base {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsFieldBase starkModel sys T P.bounds) :=
  verifyBytesPinned_soundness_v6_569_keyedFamily_field_base (Key.wireOk_spec hw) hck hks hT hma
    hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀

/-- On the event that an accepted batch fails `BatchStatementHoldsFieldPlainBase`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_plain_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T
      (BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds) := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field_base hw hck hks hT hma hbl
    hqn hqpow hcpow hadm hpinOk hmainOk s₀).mono fun _ _ _ hG hS =>
      hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
        (heights_of_verifyBytesPinnedOf hdec hsys hG)
        (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hG)

/-- On the event that an accepted batch fails `BatchStatementHoldsBase`, under the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_base`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsBase starkModel sys T P.bounds) := by
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  have := fp3Model_charP
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_field_base hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk s₀).mono fun _ _ _ hG hS =>
      hS.toInt hkey (statementOk_of_verifyBytesPinnedOf hdec hsys hstmt hG)

theorem verifyBytesPinned_soundness_v6_569_keyedFamily_checked_base {P : Profile} {k₀ : Key}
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
    PinnedFamilySound P k₀ sys T (BatchStatementHoldsBase starkModel sys T P.bounds) :=
  verifyBytesPinned_soundness_v6_569_keyedFamily_base (Key.wireOk_spec hw) hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀

/-- On the event that an accepted batch fails `BatchStatementHoldsPlainBase`. -/
theorem verifyBytesPinned_soundness_v6_569_keyedFamily_plain_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    PinnedFamilySound P k₀ sys T
      (BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds) := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_base hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀).mono fun _ _ _ hG hS =>
      hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
        (heights_of_verifyBytesPinnedOf hdec hsys hG)
        (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hG)

/-! ## The keyed theorems are the instances at `keyedAdversary` -/

section Instances

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}

theorem verifyBytesPinned_soundness_v6_569_keyed_of_keyedFamily (hw : k₀.WireOk)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed hw hck hks hT hma hbl hqn hqpow hcpow hadm
      hpinOk hmainOk hkey hstmt s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily hw hck hks hT hma hbl hqn hqpow hcpow hadm
    hpinOk hmainOk hkey hstmt s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_checked_of_keyedFamily (hw : k₀.wireOk = true)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_checked hw hck hks hT hma hbl hqn hqpow
      hcpow hadm hpinOk hmainOk hkey hstmt s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_checked hw hck hks hT hma hbl hqn hqpow hcpow
    hadm hpinOk hmainOk hkey hstmt s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_plain_of_keyedFamily (hw : k₀.wireOk = true)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_plain hw hck hks hT hma hbl hqn hqpow
      hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_plain hw hck hks hT hma hbl hqn hqpow hcpow
    hadm hpinOk hmainOk hkey hstmt hplainC s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_field_of_keyedFamily (hw : k₀.WireOk)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_field hw hck hks hT hma hbl hqn hqpow
      hcpow hadm hpinOk hmainOk s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_field hw hck hks hT hma hbl hqn hqpow hcpow
    hadm hpinOk hmainOk s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_checked_field_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_checked_field hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_plain_field_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_plain_field hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hplainC s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_plain_field hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk hplainC s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_field_base_of_keyedFamily (hw : k₀.WireOk)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_field_base hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_field_base hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_checked_field_base hw hck hks hT hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_field_base hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_plain_field_base hw hck hks hT hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_plain_field_base hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk hplainC s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_base_of_keyedFamily (hw : k₀.WireOk)
    (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_base hw hck hks hT hma hbl hqn hqpow
      hcpow hadm hpinOk hmainOk hkey hstmt s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_base hw hck hks hT hma hbl hqn hqpow hcpow
    hadm hpinOk hmainOk hkey hstmt s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_checked_base_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_checked_base hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_checked_base hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk hkey hstmt s₀).keyed

theorem verifyBytesPinned_soundness_v6_569_keyed_plain_base_of_keyedFamily
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_soundness_v6_569_keyed_plain_base hw hck hks hT hma hbl hqn
      hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀) :=
  (verifyBytesPinned_soundness_v6_569_keyedFamily_plain_base hw hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀).keyed

end Instances

end Cryptix.CertiFRI.P3.SetupKeyed
