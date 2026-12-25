import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractTight

/-!
# Binary pinned extraction with base-field tables at the tight bound

The knowledge theorems of `P3/VerifyBytesPinnedExtractBase.lean` (keys generated from fixed
traces, binary profiles, extraction at `θ = 569 / 1024`), with their hypotheses and events, for
every adversary with at most `Q` queries and every `W` bounding its transcript load on every key
(`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound `tightBound S N_T N SQ Q W`
(`P3/TightBoundDefs.lean`):

`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.

## Proof

On an accepted batch the validity predicates of the extracted family imply the base-field ones
(`extractedPlainBaseValidBytes_of_valid`, `extractedFieldPlainBaseValidBytes_of_valid`,
`extractedPlainBaseBytes_of_statementWitness`, `extractedFieldPlainBaseBytes_of_fieldWitness`), so
the event "accepted and not base-valid" is contained in the event "accepted and not valid" of the
tight knowledge theorems of `P3/VerifyBytesPinnedExtractTight.lean`, whose bound applies.

## Main results

* `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_tight`,
  `verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base_tight`: integer balance.
* `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_tight`,
  `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base_tight`: balance in the
  field.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedExtract VerifyBytesPinnedExtractMulti
  VerifyBytesPinnedExtractField TranscriptSim TightBound

/-- **`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseValidBytes`), for an
adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight`, `tightBound S N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base`, which uses only
that the batch is accepted. The key is generated inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩) _ _).trans
    (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base` at the tight bound**: its
hypotheses and event (the extracted family does not satisfy `ExtractedPlainBaseBytes`), for an
adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledge_v6_569_keyed_checked_tight`, `tightBound S N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledge_v6_569_keyed_checked_tight` composed with the event implication
of `verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base`, which uses only that the batch is
accepted. The key is generated inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base_tight {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyed_checked_tight hw hck hks
    hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytes_of_statementWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` at the tight
bound**: its hypotheses and event (the extracted family does not satisfy
`ExtractedFieldPlainBaseValidBytes`), for an adversary with at most `Q` queries and transcript load
at most `W` on every key (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight`, `tightBound S N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`,
which uses only that the batch is accepted. The key is generated inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight
    hw hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

/-- **`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base` at the tight bound**:
its hypotheses and event (the extracted family does not satisfy `ExtractedFieldPlainBaseBytes`), for
an adversary with at most `Q` queries and transcript load at most `W` on every key (`QueryCost
(transcriptLoad .v6Batch (S + 1)) W`), at the bound of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight`, `tightBound S N_T N SQ Q W`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.
It is `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight` composed with the event
implication of `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base`, which uses
only that the batch is accepted. The key is generated inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base_tight {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytes_of_fieldWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q W hadv hload output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase
