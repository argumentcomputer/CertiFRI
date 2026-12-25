import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseKeyed

/-!
# Variable-arity pinned byte-level soundness for generated keys, with base-field traces

The theorems of `P3/VerifyBytesPinnedMultiKeyed.lean` for profiles that fold with variable arity
(`Profile.multiArity`) at the two `EP1` presets, on the event that an accepted batch fails a
statement with base-field tuples or tables (`Exec/Stark/BaseFieldStatement.lean`):

* `FriParams.compact400KBBalanced`: `(logBlowup 4, 58 queries, query proof of work 28)`, arity up
  to `8`, final polynomial of length `256`; `Admissible.pinningOk` at `L = 8`;
* `FriParams.ultraCompact400KBZk`: `(logBlowup 4, 55 queries, query proof of work 30)`, arity up
  to `8`, final polynomial of length `256`; `Admissible.pinningOk` at `L = 10`, on the ordinary
  (non-hiding) proof shape: `Profile.verifyBytesPinned` accepts nothing for a hiding profile.

The bound is that of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, with
`N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`,
`SQ = S · shardQ` and `c = S + 11`:

`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

## Structure

The byte-level reduction `verifyBytesPinnedMulti_keyed_of_ideal_stmt` is stated for an arbitrary
statement `Good` on the decoded preamble: any ideal-model bound on the event that an accepted
attempt within the bounds fails `Good` becomes the byte-level bound on the event that an accepted
batch fails `Good`. The field form with base-field tuples is its instance at
`BatchStatementHoldsFieldBase`. The other forms follow from it by event implications that hold on
every accepted batch, whatever the folding arity (`fieldPlainBase_of_verifyBytesPinnedOf`,
`base_of_verifyBytesPinnedOf`, `plainBase_of_verifyBytesPinnedOf`), transferred to probabilities
by `prob_keyed_event_mono`; any other bound on the field form transfers in the same way.

## Main results

* `verifyBytesPinnedMulti_keyed_of_ideal_stmt`: the reduction, for any statement.
* `prob_keyed_event_mono` and the three event implications.
* `verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base`: balance in the field,
  base-field tuples (`BatchStatementHoldsFieldBase`).
* `verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base`: balance in the field,
  base-field tables (`BatchStatementHoldsFieldPlainBase`).
* `verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base`: balance over the integers,
  base-field tuples (`BatchStatementHoldsBase`).
* `verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base`,
  `verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base`: balance over the integers, base-field
  tables (`BatchStatementHoldsPlainBase`).
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed

/-! ## The reduction, for any statement -/

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for generated keys, variable arity,
for any statement, from the ideal-model bound.** For a profile that folds with variable arity, a
template key passing the wire and key checks, a system passing the admissibility checks at some
list bound `L`, and any statement `Good` on preambles: the byte-level bound of
`verifyBytesPinnedMulti_keyed_of_ideal`, on the event that an accepted batch fails `Good`, holds
whenever the field-level variable-arity verifier for keys generated from `T` has, for every
adversary with at most `Q` queries of which at most `Qs` squeeze, the bound
`(Qs + SQ) · (3 / 4) / 2 ^ 128 + 3 (Q + SQ + N_T) ^ 2 / (2 |D|)` on the event that an accepted
attempt within the bounds fails `Good` (`hideal`, needed only when the FRI parameters of the key
are those of the profile). -/
theorem verifyBytesPinnedMulti_keyed_of_ideal_stmt {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (Good : BatchPreamble Goldilocks Digest → Prop)
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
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
                ¬ Good (attempt out.1).2.batch.preamble)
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
              ¬ Good (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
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
    pinnedFixedTranscriptSimulationSqM (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hadm hpinOk hmainOk le_rfl le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × PinnedBatch := fun p => (p.1, pinnedBatchOf (output p.2).2.2)
  let E : Digest × PinnedBatch → Prop := fun a => ¬ Good a.2.batch.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ Good (pinnedBatchOf (output out.1.2).2.2).batch.preamble) →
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
  let cont : Digest × A → OracleComp (IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) attempt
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
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    rw [hma] at hacc
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-! ## Event implications on accepted batches -/

/-- **Transfer along an implication of statements on accepted batches.** If, on every batch that
`verifyBytesPinnedOf` accepts for a key `keyWith k₀ d`, the statement `Good₁` of its decoded
preamble implies `Good₂`, then in any experiment the event that an accepted batch fails `Good₂`
has probability at most that of the event that it fails `Good₁`. -/
theorem prob_keyed_event_mono {P : Profile} {k₀ : Key}
    {Good₁ Good₂ : BatchPreamble Goldilocks Digest → Prop}
    (himp : ∀ (G : DomainSep.KeyedInput → Digest) (d : Digest)
      (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes proofBytes =
        true →
      Good₁ (pinnedBatchOf proofBytes).batch.preamble →
      Good₂ (pinnedBatchOf proofBytes).batch.preamble)
    {A : Type} (output : A → ByteArray × ByteArray × ByteArray)
    (X : OracleComp ByteAns ((Digest × A) × Bool)) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
            (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ Good₂ (pinnedBatchOf (output out.1.2).2.2).batch.preamble) X [] ≤
      prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
            (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ Good₁ (pinnedBatchOf (output out.1.2).2.2).batch.preamble) X [] :=
  prob_mono (fun _ _ hE => ⟨hE.1, fun h => hE.2 (hE.1.elim fun G hG =>
    himp G _ _ _ _ hG.2 h)⟩) _ _

/-- **On an accepted batch for a generated key, the field statement with base-field tuples gives
the plain field statement with base-field tables**, for constraints passing
`Admissible.constraintsPlainOk` and fixed traces passing the shape check: every active circuit
has the height of its fixed trace and every trace height lies in the two-adic subgroup, whatever
the folding arity of the profile. -/
theorem fieldPlainBase_of_verifyBytesPinnedOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : BatchStatementHoldsFieldBase starkModel sys T P.bounds
      (pinnedBatchOf proofBytes).batch.preamble) :
    BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (pinnedBatchOf proofBytes).batch.preamble :=
  h.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
    (heights_of_verifyBytesPinnedOf hdec hsys hacc)
    (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hacc)

/-- **On an accepted batch for a generated key, with the statement checks of the profile on and
the integer balance check of the key, the field statement with base-field tuples gives the
integer statement with base-field tuples.** -/
theorem base_of_verifyBytesPinnedOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : BatchStatementHoldsFieldBase starkModel sys T P.bounds
      (pinnedBatchOf proofBytes).batch.preamble) :
    BatchStatementHoldsBase starkModel sys T P.bounds (pinnedBatchOf proofBytes).batch.preamble :=
  have := fp3Model_charP
  h.toInt hkey (statementOk_of_verifyBytesPinnedOf hdec hsys hstmt hacc)

/-- **On an accepted batch for a generated key, the integer statement with base-field tuples
gives the plain integer statement with base-field tables**, for constraints passing
`Admissible.constraintsPlainOk` and fixed traces passing the shape check. -/
theorem plainBase_of_verifyBytesPinnedOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : BatchStatementHoldsBase starkModel sys T P.bounds
      (pinnedBatchOf proofBytes).batch.preamble) :
    BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (pinnedBatchOf proofBytes).batch.preamble :=
  h.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT
    (heights_of_verifyBytesPinnedOf hdec hsys hacc)
    (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hacc)

/-! ## `FriParams.compact400KBBalanced` -/

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the `EP1` preset `FriParams.compact400KBBalanced`, with lookup balance in the field and
base-field tuples** (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`, final
polynomial of length `256`).

The key template `k₀` passes the executable wire check and the checks of a key with one
commitment root and describes a pinned system `sys` passing the checks of an admissible key at
`L = 8`; `T` passes the shape check of fixed traces. For every byte-level adversary with at most
`Q` queries on the bytes of every key, outputting claims, messages and a proof: in the experiment
that generates the key from `T`, runs the adversary on its bytes and then the byte-level check,
the probability that `verifyBytesPinnedOf` accepts the generated key with the adversary's output,
against an oracle agreeing with the final log, while the decoded preamble does not satisfy
`BatchStatementHoldsFieldBase` for `T` (every coordinate of every tuple of Goldilocks
coefficients), is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
`M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge`, `c = S + 11`.

The key condition: the key is generated inside the experiment from `T`; the theorem applies to an
imported key `k` exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`
(`VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base {P : Profile} {k₀ : Key}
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
  verifyBytesPinnedMulti_keyed_of_ideal_stmt
    (BatchStatementHoldsFieldBase starkModel sys T P.bounds)
    (Key.wireOk_spec hw) hck hks (multiArity_compact400KBBalanced hfri) hadm hpinOk hmainOk s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixedFieldBase_compact400KBBalanced_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of the variable-arity pinned byte-level verifier at
`FriParams.compact400KBBalanced` for keys generated from fixed traces, with every constraint
enforced on every row of base-field tables and lookup balance in the field**: the hypotheses and
the bound of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base`, with constraints
passing `Admissible.constraintsPlainOk`, on the event that an accepted batch fails
`BatchStatementHoldsFieldPlainBase`. Outside that event there are, for every pair (shard, active
circuit), a table `row → column → Goldilocks` of its fixed and main columns, equal to `T` on the
fixed columns, on every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1
tuples of Goldilocks coefficients taking the values of the tables on the rows, whose lookup
messages are balanced in `Fp3Model`.

The bound: `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`. The key is generated inside the
experiment from `T`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base hw hck hks hT hfri hadm
      hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_keyed_event_mono (fun _ _ _ _ _ hacc h =>
      fieldPlainBase_of_verifyBytesPinnedOf hdec hsys hfixed hplainC hT hacc h) output _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of the variable-arity pinned byte-level verifier at
`FriParams.compact400KBBalanced` for keys generated from fixed traces, with base-field tuples**:
the hypotheses and the bound of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, on the
event that the decoded preamble of an accepted batch does not satisfy `BatchStatementHoldsBase`
for `T`: the statement `BatchStatementHolds` (integer lookup balance) with every coordinate of
every tuple of Goldilocks coefficients.

The bound: `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`. The key is generated inside the
experiment from `T`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base {P : Profile} {k₀ : Key}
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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base hw hck hks hT hfri hadm
      hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_keyed_event_mono (fun _ _ _ _ _ hacc h =>
      base_of_verifyBytesPinnedOf hdec hsys hkey hstmt hacc h) output _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of the variable-arity pinned byte-level verifier at
`FriParams.compact400KBBalanced` for keys generated from fixed traces, with every constraint
enforced on every row of base-field tables**: the hypotheses and the bound of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, with constraints passing
`Admissible.constraintsPlainOk`, on the event that an accepted batch fails
`BatchStatementHoldsPlainBase`. Outside that event there are, for every pair (shard, active
circuit), a table `row → column → Goldilocks` of its fixed and main columns, equal to `T` on the
fixed columns, on every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1
tuples of Goldilocks coefficients taking the values of the tables on the rows, whose lookup
messages are balanced message by message over the integers.

The bound: `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`. The key is generated inside the
experiment from `T`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base hw hck hks hT hfri hadm
      hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_keyed_event_mono (fun _ _ _ _ _ hacc h =>
      plainBase_of_verifyBytesPinnedOf hdec hsys hfixed hplainC hT hacc h) output _).trans
      (hbound A adv Q hadv output)⟩

/-! ## `FriParams.ultraCompact400KBZk` -/

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces,
at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`, with lookup balance in
the field and base-field tuples** (`logBlowup 4`, `55` queries, query proof of work `30`, arity
up to `8`, final polynomial of length `256`), with the checks of an admissible key at `L = 10`;
otherwise as `verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base`.
`Profile.verifyBytesPinned` accepts nothing for a hiding profile, so the statement is about the
ordinary proof shape.

The bound: `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`. The key is generated inside the
experiment from `T`; the theorem applies to an imported key `k` exactly when
`k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`
(`VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base`). -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base {P : Profile} {k₀ : Key}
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
  verifyBytesPinnedMulti_keyed_of_ideal_stmt
    (BatchStatementHoldsFieldBase starkModel sys T P.bounds)
    (Key.wireOk_spec hw) hck hks (multiArity_ultraCompact400KBZk hfri) hadm hpinOk hmainOk s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_pinnedFixedFieldBase_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of the variable-arity pinned byte-level verifier at the FRI
parameters of `FriParams.ultraCompact400KBZk` for keys generated from fixed traces, with every
constraint enforced on every row of base-field tables and lookup balance in the field**: the
hypotheses and the bound of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base`,
with constraints passing `Admissible.constraintsPlainOk`, on the event that an accepted batch
fails `BatchStatementHoldsFieldPlainBase`; otherwise as
`verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base hw hck hks hT hfri hadm
      hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_keyed_event_mono (fun _ _ _ _ _ hacc h =>
      fieldPlainBase_of_verifyBytesPinnedOf hdec hsys hfixed hplainC hT hacc h) output _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of the variable-arity pinned byte-level verifier at the FRI
parameters of `FriParams.ultraCompact400KBZk` for keys generated from fixed traces, with
base-field tuples**: the hypotheses and the bound of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, on the event that the decoded preamble of
an accepted batch does not satisfy `BatchStatementHoldsBase` for `T`; otherwise as
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base {P : Profile} {k₀ : Key}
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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base hw hck hks hT hfri hadm
      hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_keyed_event_mono (fun _ _ _ _ _ hacc h =>
      base_of_verifyBytesPinnedOf hdec hsys hkey hstmt hacc h) output _).trans
      (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of the variable-arity pinned byte-level verifier at the FRI
parameters of `FriParams.ultraCompact400KBZk` for keys generated from fixed traces, with every
constraint enforced on every row of base-field tables**: the hypotheses and the bound of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, with constraints passing
`Admissible.constraintsPlainOk`, on the event that an accepted batch fails
`BatchStatementHoldsPlainBase`; otherwise as
`verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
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
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base hw hck hks hT hfri hadm
      hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_keyed_event_mono (fun _ _ _ _ _ hacc h =>
      plainBase_of_verifyBytesPinnedOf hdec hsys hfixed hplainC hT hacc h) output _).trans
      (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
