import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedField

/-!
# Pinned byte-level soundness for generated keys, with base-field traces

The theorems of `P3/VerifyBytesPinnedKeyed.lean`, `P3/VerifyBytesPinnedKeyedPlain.lean` and
`P3/VerifyBytesPinnedKeyedField.lean` conclude with statements whose tuples are polynomials over
`Fp3Model`, the cubic extension of Goldilocks. The theorems of this file have the same hypotheses
and the same bounds, on the event that an accepted batch fails the same statement with
base-field tuples (`Exec/Stark/BaseFieldStatement.lean`): every coordinate of every tuple has
Goldilocks coefficients, and in the plain forms the fixed and main traces are tables
`row → column → Goldilocks` on which every zero of every circuit vanishes in
`GoldilocksField = ZMod p`, the constants read through `Goldilocks.toZMod`.

## Which coordinates are base-valued

All of them. The fixed trace, the main trace, the lookup (stage-2) trace and the quotient are
committed as Merkle trees whose leaves are rows of Goldilocks elements; the stage-2 accumulators
and the quotient chunks, extension elements, are committed as three Goldilocks columns each. The
extension field appears in the statement only through the challenges and the lookup balance: the
lookup messages and multiplicities of the tuples are values of the base-field tables, and their
balance (by fingerprint in `Fp3Model`, or over the integers) is stated in `Fp3Model`.

## The bound and the key

The bound is that of `verifyBytesPinned_soundness_v6_569_keyed`, with `N_T = fixedRootQueries`,
`N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQ` and `c = S + 11`:

`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key is generated inside the experiment from the fixed traces `T` (`keyedAdversary`): the
theorem applies to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`,
which a consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`, `keyedExperiment_root_eq_fixedRoot`;
`verifyBytesPinned_soundness_v6_569_imported_plain_base` in
`P3/VerifyBytesPinnedBaseImported.lean` states the whole chain from the key bytes).

## Main results

* `verifyBytesPinned_soundness_v6_569_keyed_field_base`,
  `verifyBytesPinned_soundness_v6_569_keyed_checked_field_base`: balance in the field.
* `verifyBytesPinned_soundness_v6_569_keyed_plain_field_base`: balance in the field, base-field
  tables.
* `verifyBytesPinned_soundness_v6_569_keyed_base`,
  `verifyBytesPinned_soundness_v6_569_keyed_checked_base`: balance over the integers.
* `verifyBytesPinned_soundness_v6_569_keyed_plain_base`: balance over the integers, base-field
  tables.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed

/-! ## What acceptance gives -/

/-- `twoAdic_of_verifyBytesPinnedOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem twoAdic_of_verifyBytesPinnedOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  obtain ⟨-, -, key, sys', expected, msgs, pb, hk, hs, -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  simp only [Profile.pinnedBatchCheckOfWith, Bool.and_eq_true] at hchk
  intro q hq
  have h := twoAdic_of_verifyBatchPinnedWith (qlog := qlog) (sys := sys.withFixedCommit d) hfixed hchk.2 q hq
  omega

/-- **An accepted batch for a generated key has every trace height within the two-adic subgroup
of Goldilocks**, with the blowup. -/
theorem twoAdic_of_verifyBytesPinnedOf {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) :=
  twoAdic_of_verifyBytesPinnedOfWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys)
    (hfixed := hfixed) (hacc := hacc)

/-- **An accepted batch for a generated key, with the statement checks of the profile on, has
claims and messages that pass `statementOk`.** -/
theorem statementOk_of_verifyBytesPinnedOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hstmt : P.statementChecks = true) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    Model.statementOk sys (Model.preambleClaims (pinnedBatchOf proofBytes).batch.preamble)
      (pinnedBatchOf proofBytes).batch.preamble.messages = true := by
  obtain ⟨-, -, key, sys', expected, msgs, pb, hk, hs, -, -, -, hb, -, -, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  have h := Profile.statementAdmitted_spec hadmit hstmt
  rw [← hcl, ← hml, batchClaims_eq, statementOk_withFixedCommit] at h
  exact h

/-! ## Soundness -/

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed
traces, with lookup balance in the field and base-field tuples**: the hypotheses and the bound of
`verifyBytesPinned_soundness_v6_569_keyed_field`, on the event that the decoded preamble of an
accepted batch does not satisfy `BatchStatementHoldsFieldBase` for `T`: every coordinate of
every tuple of the statement has Goldilocks coefficients.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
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
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedFixedTranscriptSimulationSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let E : Digest × PinnedBatch → Prop := fun a =>
    ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds
          (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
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
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  let cont : Digest × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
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
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds false
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt :=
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
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of the pinned byte-level verifier for keys generated from fixed
traces, with lookup balance in the field and base-field tuples**, for a template key whose wire
widths pass the executable check `Key.wireOk`.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_checked_field_base {P : Profile} {k₀ : Key}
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
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldBase starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_keyed_field_base (Key.wireOk_spec hw) hck hks hT hma hbl hqn
    hqpow hcpow hadm hpinOk hmainOk s₀

/-- **Random-oracle soundness of the pinned byte-level verifier for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables and lookup balance in
the field**, for a template key whose wire widths pass `Key.wireOk` and whose constraints pass
`Admissible.constraintsPlainOk`: the hypotheses and the bound of
`verifyBytesPinned_soundness_v6_569_keyed_plain_field`, on the event that an accepted batch fails
`BatchStatementHoldsFieldPlainBase`. Outside that event there are, for every pair (shard, active
circuit), a table `row → column → Goldilocks` of its fixed and main columns, equal to `T` on the
fixed columns, on every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1
tuples of Goldilocks coefficients taking the values of the tables on the rows, whose lookup
messages are balanced in `Fp3Model`.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_keyed_checked_field_base
    hw hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
        (heights_of_verifyBytesPinnedOf hdec hsys hG.2)
        (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed
traces, with base-field tuples**: the hypotheses and the bound of
`verifyBytesPinned_soundness_v6_569_keyed`, on the event that the decoded preamble of an accepted
batch does not satisfy `BatchStatementHoldsBase` for `T`: the statement `BatchStatementHolds`
with every coordinate of every tuple of Goldilocks coefficients.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_base {P : Profile} {k₀ : Key}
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
              ¬ BatchStatementHoldsBase starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_keyed_field_base hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  have := fp3Model_charP
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      hS.toInt hkey (statementOk_of_verifyBytesPinnedOf hdec hsys hstmt hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of the pinned byte-level verifier for keys generated from fixed
traces, with base-field tuples**, for a template key whose wire widths pass the executable check
`Key.wireOk`.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_checked_base {P : Profile} {k₀ : Key}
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
              ¬ BatchStatementHoldsBase starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_keyed_base (Key.wireOk_spec hw) hck hks hT hma hbl hqn hqpow
    hcpow hadm hpinOk hmainOk hkey hstmt s₀

/-- **Random-oracle soundness of the pinned byte-level verifier for keys generated from fixed
traces, with every constraint enforced on every row of base-field tables**, for a template key
whose wire widths pass `Key.wireOk` and whose constraints pass `Admissible.constraintsPlainOk`:
the hypotheses and the bound of `verifyBytesPinned_soundness_v6_569_keyed_plain`, on the event
that an accepted batch fails `BatchStatementHoldsPlainBase`. Outside that event there are, for
every pair (shard, active circuit), a table `row → column → Goldilocks` of its fixed and main
columns, equal to `T` on the fixed columns, on every row of which every zero of the circuit
vanishes in `ZMod p`, and stage-1 tuples of Goldilocks coefficients taking the values of the
tables on the rows, whose lookup messages are balanced message by message over the
integers.

The bound, with `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge` and `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key condition: the key is generated inside the experiment from `T`, and the theorem applies
to an imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`, which a
consumer establishes by running `FixedKeygen.fixedRoot sys T` and comparing it with the
commitment of the key (`FixedKeygenEq.fixedRoot_eq`,
`FixedKeygenEq.keyedExperiment_root_eq_fixedRoot`,
`VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain_base {P : Profile} {k₀ : Key}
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
              ¬ BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_keyed_checked_base hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      hS.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
        (heights_of_verifyBytesPinnedOf hdec hsys hG.2)
        (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed
