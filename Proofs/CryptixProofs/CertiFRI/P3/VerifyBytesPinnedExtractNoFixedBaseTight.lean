import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiTight

/-!
# Pinned extraction for keys without fixed traces, with base-field tables, at the tight bound

The knowledge and soundness theorems of `P3/VerifyBytesPinnedExtractNoFixedBase.lean` (keys
without fixed traces, binary at `v6`, `θ = 569 / 1024`, and 8-ary at the `EP1` presets
`FriParams.compact400KBBalanced`, `θ = 77 / 256`, and `FriParams.ultraCompact400KBZk`,
`θ = 37 / 128`), with their hypotheses and events, for every adversary with at most `Q` queries
and every `W` bounding its transcript load on every key
(`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound `tightBound S 0 N SQ Q W`
(`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.

## Proof

On an accepted batch the validity predicates of the extracted family imply the base-field ones
(`extractedFieldPlainBaseValidBytesKey_of_valid`, `extractedPlainBaseValidBytesKey_of_valid`,
`extractedFieldPlainBaseBytesKey_of_fieldWitness`, `extractedPlainBaseBytesKey_of_fieldWitness`,
the integer-balance forms with `balanceKeyOk` and the statement checks), so the event "accepted
and not base-valid" is contained in the event "accepted and not valid" of the tight knowledge
theorems of `P3/VerifyBytesPinnedExtractMultiTight.lean`, whose bound applies. The soundness
theorems follow, a valid base extraction being a witness of the base statement.

## Main results

* `verifyBytesPinned_knowledgeField_X_noFixed{_unique,}_plain_field_base_tight`, for `X` one of
  `v6_569`, `ep1Balanced`, `ep1UltraZk`: balance in the field.
* `verifyBytesPinned_knowledge_X_noFixed{_unique,}_plain_base_tight`: integer balance.
* `verifyBytesPinned_soundness_{ep1Balanced,ep1UltraZk}_noFixed_plain{_field,}_base_tight`:
  soundness with base-field tables.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteFaithful IdealCoords TranscriptSim ExtractWords CommitOutputs ChainCoupling
  VerifyBytesPinnedExtract VerifyBytesPinnedNoFixed PinnedWalk VerifyBytesPinnedExtractNoFixed
  TightBound

/-- **`verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base` at the tight
bound**: its hypotheses and event (the extracted family does not satisfy
`ExtractedFieldPlainBaseValidBytesKey`), for an adversary with at most `Q` queries and transcript
load at most `W` on every key (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base`, which uses
only that the batch is accepted. The key commits to no fixed trace, and the adversary receives its
bytes. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedFieldPlainBaseValidBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight hw hck
    hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedFieldPlainBaseBytesKey`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_v6_569_noFixed_tight` composed with the event implication of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base`, which uses only that the batch
is accepted. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedFieldPlainBaseBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_tight hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseValidBytesKey`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base`, which uses only that
the batch is accepted. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedPlainBaseValidBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight hw hck
    hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_v6_569_noFixed_plain_base` at the tight bound**: its hypotheses
and event (the extracted family does not satisfy `ExtractedPlainBaseBytesKey`), for an adversary
with at most `Q` queries and transcript load at most `W` on every key (`QueryCost (transcriptLoad
.v6Batch (S + 1)) W`), at the bound of `verifyBytesPinned_knowledgeField_v6_569_noFixed_tight`,
`tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_v6_569_noFixed_tight` composed with the event implication of
`verifyBytesPinned_knowledge_v6_569_noFixed_plain_base`, which uses only that the batch is accepted.
The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_v6_569_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedPlainBaseBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_tight hw hck hks
    hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base` at the tight
bound**: its hypotheses and event (the extracted family does not satisfy
`ExtractedFieldPlainBaseValidBytesKey`), for an adversary with at most `Q` queries and transcript
load at most `W` on every key (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base`, which
uses only that the batch is accepted. The key commits to no fixed trace, and the adversary receives
its bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedFieldPlainBaseValidBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base` at the tight bound**:
its hypotheses and event (the extracted family does not satisfy `ExtractedFieldPlainBaseBytesKey`),
for an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base`, which uses
only that the batch is accepted. The key commits to no fixed trace, and the adversary receives its
bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedFieldPlainBaseBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseValidBytesKey`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base`, which uses only
that the batch is accepted. The key commits to no fixed trace, and the adversary receives its bytes.
-/
theorem verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedPlainBaseValidBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseBytesKey`), for an
adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight` composed with the event
implication of `verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base`, which uses only that
the batch is accepted. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedPlainBaseBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base` at the tight bound**: its
hypotheses and event (an accepted batch fails `BatchStatementHoldsFieldPlainBase`), for an adversary
with at most `Q` queries and transcript load at most `W` on every key (`QueryCost (transcriptLoad
.v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base_tight`, `tightBound S 0 N SQ
Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base_tight` composed with
`holds`, a valid base extraction being a witness of the base statement. The key commits to no fixed
trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf hfri
    hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base` at the tight bound**: its
hypotheses and event (an accepted batch fails `BatchStatementHoldsPlainBase`), for an adversary with
at most `Q` queries and transcript load at most `W` on every key (`QueryCost (transcriptLoad
.v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base_tight` composed with `holds`, a
valid base extraction being a witness of the base statement. The key commits to no fixed trace, and
the adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base` at the tight
bound**: its hypotheses and event (the extracted family does not satisfy
`ExtractedFieldPlainBaseValidBytesKey`), for an adversary with at most `Q` queries and transcript
load at most `W` on every key (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base`, which
uses only that the batch is accepted. The key commits to no fixed trace, and the adversary receives
its bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedFieldPlainBaseValidBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base` at the tight bound**:
its hypotheses and event (the extracted family does not satisfy `ExtractedFieldPlainBaseBytesKey`),
for an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base`, which uses
only that the batch is accepted. The key commits to no fixed trace, and the adversary receives its
bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedFieldPlainBaseBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseValidBytesKey`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base`, which uses only
that the batch is accepted. The key commits to no fixed trace, and the adversary receives its bytes.
-/
theorem verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedPlainBaseValidBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseBytesKey`), for an
adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight` composed with the event
implication of `verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base`, which uses only that the
batch is accepted. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ ExtractedPlainBaseBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight hw hck
    hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base` at the tight bound**: its
hypotheses and event (an accepted batch fails `BatchStatementHoldsFieldPlainBase`), for an adversary
with at most `Q` queries and transcript load at most `W` on every key (`QueryCost (transcriptLoad
.v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base_tight`, `tightBound S 0 N SQ Q
W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base_tight` composed with
`holds`, a valid base extraction being a witness of the base statement. The key commits to no fixed
trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf hfri
    hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base` at the tight bound**: its
hypotheses and event (an accepted batch fails `BatchStatementHoldsPlainBase`), for an adversary with
at most `Q` queries and transcript load at most `W` on every key (`QueryCost (transcriptLoad
.v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base_tight`, `tightBound S 0 N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = Q + N`, `M = N (S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base_tight` composed with `holds`, a
valid base extraction being a witness of the base statement. The key commits to no fixed trace, and
the adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base_tight hw
    hck hks hnf hfri hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q W hadv hload output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase
