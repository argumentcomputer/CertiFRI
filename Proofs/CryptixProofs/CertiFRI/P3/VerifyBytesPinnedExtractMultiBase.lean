import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBase

/-!
# Straight-line extraction for the 8-ary pinned byte-level verifier with base-field tables

The 8-ary knowledge theorems of `P3/VerifyBytesPinnedExtractMulti.lean` and
`P3/VerifyBytesPinnedExtractMultiField.lean`, at the `EP1` presets
`FriParams.compact400KBBalanced` (`θ = 77 / 256`) and `FriParams.ultraCompact400KBZk`
(`θ = 37 / 128`), both of `logBlowup 4`, so `1 < θ * 2 ^ 4`, conclude with the validity predicates
`ExtractedValidBytes` and `ExtractedValidBytesField` of the binary extractor, whose witness parts
are statements over `Fp3Model` with challenges. The theorems of this file have the same hypotheses
(plus `Admissible.constraintsPlainOk`) and the same bounds, on the event that the extracted family
fails the validity predicates with base-field tables of `P3/VerifyBytesPinnedExtractBase.lean`.
They are the existing theorems composed with the event implications
`extractedPlainBaseValidBytes_of_valid`, `extractedFieldPlainBaseValidBytes_of_valid`,
`extractedPlainBaseBytes_of_statementWitness` and `extractedFieldPlainBaseBytes_of_fieldWitness`,
which use only that the batch is accepted: the extracted family is selected in Johnson balls under
base-field rows, so it has Goldilocks coefficients.

## Main results

* `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_plain_base`,
  `verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_plain_base`,
  `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_plain_base`,
  `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_plain_base`: integer balance.
* `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base`,
  `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_plain_field_base`,
  `verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base`,
  `verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_plain_field_base`: balance in the
  field.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedExtract VerifyBytesPinnedExtractMulti
  VerifyBytesPinnedExtractField
open Polynomial

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces, with
base-field tables and unique stage-1 tuples, at the `EP1` preset `FriParams.compact400KBBalanced`
(`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`).** The hypotheses of
`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 77 / 256` from the final
byte-level log, the digest of the key and the proof does not satisfy `ExtractedPlainBaseValidBytes`
(base-field tables of its stage-1 projections, equal to `T` on the fixed columns, every zero
vanishing on every row in `ZMod p`, lookup messages balanced over the integers, and its stage-1
tuples the only pinned members of their stage-1 balls) is at most the bound of
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, the bound of
`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique`. The key is generated inside the
experiment from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedPlainBaseValidBytes k₀ sys T P.bounds (77 / 256) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces, with
base-field tables, at the `EP1` preset `FriParams.compact400KBBalanced` (`logBlowup 4`, `58`
queries, query proof of work `28`, arity up to `8`).** The hypotheses of
`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 77 / 256` from the final
byte-level log, the digest of the key and the proof does not satisfy `ExtractedPlainBaseBytes`
(base-field tables of its stage-1 projections, equal to `T` on the fixed columns, every zero
vanishing on every row in `ZMod p`, lookup messages balanced over the integers) is at most the bound
of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, the bound of
`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked`. The key is generated inside the experiment
from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedPlainBaseBytes k₀ sys T P.bounds (77 / 256) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_keyed_checked
    hw hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytes_of_statementWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, with base-field tables and unique stage-1 tuples, at the `EP1` preset
`FriParams.compact400KBBalanced` (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to
`8`).** The hypotheses of `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique` and
constraints that pass `Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf`
accepts the generated key with the adversary's output while the family extracted at `θ = 77 / 256`
from the final byte-level log, the digest of the key and the proof does not satisfy
`ExtractedFieldPlainBaseValidBytes` (base-field tables of its stage-1 projections, equal to `T` on
the fixed columns, every zero vanishing on every row in `ZMod p`, lookup messages balanced in
`Fp3Model`, and its stage-1 tuples the only pinned members of their stage-1 balls) is at most the
bound of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique`. The key is generated inside the
experiment from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (77 / 256) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, with base-field tables, at the `EP1` preset
`FriParams.compact400KBBalanced` (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to
`8`).** The hypotheses of `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked` and
constraints that pass `Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf`
accepts the generated key with the adversary's output while the family extracted at `θ = 77 / 256`
from the final byte-level log, the digest of the key and the proof does not satisfy
`ExtractedFieldPlainBaseBytes` (base-field tables of its stage-1 projections, equal to `T` on the
fixed columns, every zero vanishing on every row in `ZMod p`, lookup messages balanced in
`Fp3Model`) is at most the bound of `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`, the
bound of `verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked`. The key is generated inside
the experiment from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedFieldPlainBaseBytes k₀ sys T P.bounds (77 / 256) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytes_of_fieldWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces, with
base-field tables and unique stage-1 tuples, at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to
`8`), non-hiding proof shape.** The hypotheses of
`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 37 / 128` from the final
byte-level log, the digest of the key and the proof does not satisfy `ExtractedPlainBaseValidBytes`
(base-field tables of its stage-1 projections, equal to `T` on the fixed columns, every zero
vanishing on every row in `ZMod p`, lookup messages balanced over the integers, and its stage-1
tuples the only pinned members of their stage-1 balls) is at most the bound of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, the bound of
`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique`. The key is generated inside the
experiment from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedPlainBaseValidBytes k₀ sys T P.bounds (37 / 128) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for keys generated from fixed traces, with
base-field tables, at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`
(`logBlowup 4`, `55` queries, query proof of work `30`, arity up to `8`), non-hiding proof shape.**
The hypotheses of `verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 37 / 128` from the final
byte-level log, the digest of the key and the proof does not satisfy `ExtractedPlainBaseBytes`
(base-field tables of its stage-1 projections, equal to `T` on the fixed columns, every zero
vanishing on every row in `ZMod p`, lookup messages balanced over the integers) is at most the bound
of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, the bound of
`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked`. The key is generated inside the experiment
from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_plain_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedPlainBaseBytes k₀ sys T P.bounds (37 / 128) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked
    hw hck hks hT hfri hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytes_of_statementWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, with base-field tables and unique stage-1 tuples, at the FRI parameters
of the `EP1` preset `FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of
work `30`, arity up to `8`), non-hiding proof shape.** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 37 / 128` from the final
byte-level log, the digest of the key and the proof does not satisfy
`ExtractedFieldPlainBaseValidBytes` (base-field tables of its stage-1 projections, equal to `T` on
the fixed columns, every zero vanishing on every row in `ZMod p`, lookup messages balanced in
`Fp3Model`, and its stage-1 tuples the only pinned members of their stage-1 balls) is at most the
bound of `verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique`. The key is generated inside the
experiment from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (37 / 128) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for keys
generated from fixed traces, with base-field tables, at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to
`8`), non-hiding proof shape.** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 37 / 128` from the final
byte-level log, the digest of the key and the proof does not satisfy `ExtractedFieldPlainBaseBytes`
(base-field tables of its stage-1 projections, equal to `T` on the fixed columns, every zero
vanishing on every row in `ZMod p`, lookup messages balanced in `Fp3Model`) is at most the bound of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked`, the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked`. The key is generated inside the
experiment from `T`; the theorem applies to an imported key `k` exactly when `k = keyWith k₀
(FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
              ¬ ExtractedFieldPlainBaseBytes k₀ sys T P.bounds (37 / 128) l out.1.1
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
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked
    hw hck hks hT hfri hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytes_of_fieldWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase
