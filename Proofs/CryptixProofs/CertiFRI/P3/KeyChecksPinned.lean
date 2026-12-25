import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMulti
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBinField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseNoFixed

/-!
# The pinned byte-level theorems over the key checkers

Each theorem here is a theorem about `Profile.verifyBytesPinned` restated with a single
hypothesis on the key, its fixed traces and the profile, the checker of its family returning
`true` (`Cryptix/CertiFRI/P3/KeyChecks.lean`), besides the query bound of the adversary. The system the
statement is about is the one the key describes, which the checker requires to exist; the
conclusion names it.

Where the theorem is proved at several presets with the same statement (the agreement parameter
of the extractors being `Preset.theta`), it is restated once for every pinned preset `pre`:

| Theorem | Checker | Presets | Conclusion |
|---|---|---|---|
| `verifyBytesPinned_soundness_keyed_checked` | `keyChecksPinned pre k₀ T true false` | binary, balanced, ultraZk | `BatchStatementHolds` |
| `verifyBytesPinned_knowledge_keyed_unique_checked` | `keyChecksPinned pre k₀ T true false` | binary, balanced, ultraZk | `ExtractedValidBytes` |
| `verifyBytesPinned_knowledgeField_keyed_unique_checked` | `keyChecksPinned pre k₀ T false false` | binary, balanced, ultraZk | `ExtractedValidBytesField` |
| `verifyBytesPinned_knowledgeField_noFixed_plain_checked` | `keyChecksPinnedNoFixed pre k false true` | binary, balanced, ultraZk | `FieldWitnessPlain` of the extractor |
| `verifyBytesPinned_soundness_v6_569_keyed_plain_base_checked` | `keyChecksPinned .binary k₀ T true true` | binary | `BatchStatementHoldsPlainBase` |
| `verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_checked` | `keyChecksPinned .binary k₀ T false true` | binary | `BatchStatementHoldsFieldPlainBase` |
| `verifyBytesPinned_soundness_v6_569_imported_plain_base_checked` | `keyChecksPinnedImported .binary vkBytes T true true` | binary | `BatchStatementHoldsPlainBase` |
| `verifyBytesPinned_soundness_v6_569_noFixed_plain_base_checked` | `keyChecksPinnedNoFixed .binary k true true` | binary | `BatchStatementHoldsPlainBase` |
| `verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_checked` | `keyChecksPinnedNoFixed .binary k false true` | binary | `BatchStatementHoldsFieldPlainBase` |
-/

namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedExtract VerifyBytesPinnedExtractMulti
  VerifyBytesPinnedNoFixed VerifyBytesPinnedExtractNoFixed
open Polynomial

/-! ## Keys generated from fixed traces, at every pinned preset -/

/-- **Soundness of the pinned verifier for a key generated from fixed traces, over the key
checks.** If `Profile.keyChecksPinned pre k₀ T true false` returns `true`, the template `k₀`
describes a pinned system `sys` and the statement of
`verifyBytesPinned_soundness_v6_569_keyed_checked` (at `pre = .binary`),
`verifyBytesPinned_soundness_ep1Balanced_keyed_checked` (`.balanced`) or
`verifyBytesPinned_soundness_ep1UltraZk_keyed_checked` (`.ultraZk`) holds of it. -/
theorem verifyBytesPinned_soundness_keyed_checked {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedTrace Goldilocks} (hchk : P.keyChecksPinned pre k₀ T true false = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksPinned_spec hchk
  obtain ⟨hpre, hfri, hadm, hpin, hmain, hbal, -⟩ := pinnedSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytesPinned_soundness_v6_569_keyed_checked hw hck hks hT hma hbl hqn hqpow hcpow
      hadm hpin hmain hkey hstmt default
  | balanced =>
    exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked hw hck
      hks hT (Preset.friOk_balanced hfri) hadm hpin hmain hkey hstmt default
  | ultraZk =>
    exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked hw hck
      hks hT (Preset.friOk_ultraZk hfri) hadm hpin hmain hkey hstmt default
  | fast | balancedLb5 | ultraZkLb5 | fastLb5 => exact absurd hpre (by decide)

/-- **Straight-line extraction for the pinned verifier and a key generated from fixed traces,
over the key checks.** The statement of `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique`,
`verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique` and
`verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique`, at the agreement `pre.theta` of the
preset. -/
theorem verifyBytesPinned_knowledge_keyed_unique_checked {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedTrace Goldilocks} (hchk : P.keyChecksPinned pre k₀ T true false = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ ExtractedValidBytes k₀ sys T P.bounds pre.theta l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksPinned_spec hchk
  obtain ⟨hpre, hfri, hadm, hpin, hmain, hbal, -⟩ := pinnedSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytesPinned_knowledge_v6_569_keyed_checked_unique hw hck hks hT hma hbl hqn hqpow
      hcpow hadm hpin hmain hkey hstmt default
  | balanced =>
    exact verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique hw hck hks hT
      (Preset.friOk_balanced hfri) hadm hpin hmain hkey hstmt default
  | ultraZk =>
    exact verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique hw hck hks hT
      (Preset.friOk_ultraZk hfri) hadm hpin hmain hkey hstmt default
  | fast | balancedLb5 | ultraZkLb5 | fastLb5 => exact absurd hpre (by decide)

/-- **Straight-line extraction with balance in the field for the pinned verifier and a key
generated from fixed traces, over the key checks.** The statement of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique`,
`verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique` and
`verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique`, at the agreement `pre.theta`. -/
theorem verifyBytesPinned_knowledgeField_keyed_unique_checked {P : Profile} {pre : Preset}
    {k₀ : Key} {T : FixedTrace Goldilocks} (hchk : P.keyChecksPinned pre k₀ T false false = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ ExtractedValidBytesField k₀ sys T P.bounds pre.theta l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksPinned_spec hchk
  obtain ⟨hpre, hfri, hadm, hpin, hmain, -, -⟩ := pinnedSysOk_spec hsys
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique
      hw hck hks hT hma hbl hqn hqpow hcpow hadm hpin hmain default
  | balanced =>
    exact verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique hw hck hks hT
      (Preset.friOk_balanced hfri) hadm hpin hmain default
  | ultraZk =>
    exact verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique hw hck hks hT
      (Preset.friOk_ultraZk hfri) hadm hpin hmain default
  | fast | balancedLb5 | ultraZkLb5 | fastLb5 => exact absurd hpre (by decide)

/-! ## Keys without fixed traces, at every pinned preset -/

/-- **Straight-line extraction of plain witnesses for the pinned verifier and a key without fixed
traces, over the key checks.** The statement of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_plain`,
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain` and
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain`, at the agreement `pre.theta`. -/
theorem verifyBytesPinned_knowledgeField_noFixed_plain_checked {P : Profile} {pre : Preset}
    {k : Key} (hchk : P.keyChecksPinnedNoFixed pre k false true = true) :
    ∃ sys, k.toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ FieldWitnessPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble
                (fun h p =>
                  projTuple1 _ (extractBytesKey k sys pre.theta l (output out.1).2.2 h p)))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksPinnedNoFixed_spec hchk
  obtain ⟨hpre, hfri, hadm, hpin, hmain, -, hpl⟩ := pinnedSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytesPinned_knowledgeField_v6_569_noFixed_plain hw hck hks hnf hma hbl hqn hqpow
      hcpow hadm hpin hmain default hplainC
  | balanced =>
    exact verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain hw hck hks hnf
      (Preset.friOk_balanced hfri) hadm hpin hmain default hplainC
  | ultraZk =>
    exact verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain hw hck hks hnf
      (Preset.friOk_ultraZk hfri) hadm hpin hmain default hplainC
  | fast | balancedLb5 | ultraZkLb5 | fastLb5 => exact absurd hpre (by decide)

/-! ## The binary preset -/

/-- **The plain statement over the base field for a key generated from fixed traces, over the key
checks**: `verifyBytesPinned_soundness_v6_569_keyed_plain_base` with its hypotheses on the key,
the fixed traces and the profile replaced by `Profile.keyChecksPinned .binary k₀ T true true`. -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain_base_checked {P : Profile} {k₀ : Key}
    {T : FixedTrace Goldilocks} (hchk : P.keyChecksPinned .binary k₀ T true true = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksPinned_spec hchk
  obtain ⟨-, hfri, hadm, hpin, hmain, hbal, hpl⟩ := pinnedSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
  exact ⟨sys, hks, verifyBytesPinned_soundness_v6_569_keyed_plain_base hw hck hks hT hma hbl hqn
    hqpow hcpow hadm hpin hmain hkey hstmt (hpl rfl) default⟩

/-- **The plain statement over the base field with balance in the field for a key generated from
fixed traces, over the key checks**: `verifyBytesPinned_soundness_v6_569_keyed_plain_field_base`
with its hypotheses on the key, the fixed traces and the profile replaced by
`Profile.keyChecksPinned .binary k₀ T false true`. -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_checked {P : Profile}
    {k₀ : Key} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinned .binary k₀ T false true = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksPinned_spec hchk
  obtain ⟨-, hfri, hadm, hpin, hmain, -, hpl⟩ := pinnedSysOk_spec hsys
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
  exact ⟨sys, hks, verifyBytesPinned_soundness_v6_569_keyed_plain_field_base hw hck hks hT hma
    hbl hqn hqpow hcpow hadm hpin hmain (hpl rfl) default⟩

/-- **The plain statement over the base field for a key given as bytes, over the key checks**:
`verifyBytesPinned_soundness_v6_569_imported_plain_base` with its hypotheses on the key bytes, the
fixed traces and the profile replaced by `Profile.keyChecksPinnedImported .binary vkBytes T true
true`, which decodes the key and recomputes its root from `T`. -/
theorem verifyBytesPinned_soundness_v6_569_imported_plain_base_checked {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T true true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toPinnedSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨-, hfri, hadm, hpin, hmain, hbal, hpl⟩ := pinnedSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
  exact ⟨k, sys, hdec, hks,
    VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base hdec hw hck
      hks hT hroot hma hbl hqn hqpow hcpow hadm hpin hmain hkey hstmt (hpl rfl) default⟩

/-- **The plain statement over the base field for a key without fixed traces, over the key
checks**: `verifyBytesPinned_soundness_v6_569_noFixed_plain_base` with its hypotheses on the key
and the profile replaced by `Profile.keyChecksPinnedNoFixed .binary k true true`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_base_checked {P : Profile} {k : Key}
    (hchk : P.keyChecksPinnedNoFixed .binary k true true = true) :
    ∃ sys, k.toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksPinnedNoFixed_spec hchk
  obtain ⟨-, hfri, hadm, hpin, hmain, hbal, hpl⟩ := pinnedSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
  exact ⟨sys, hks, verifyBytesPinned_soundness_v6_569_noFixed_plain_base hw hck hks hnf hma hbl hqn
    hqpow hcpow hadm hpin hmain hkey hstmt (hpl rfl) default⟩

/-- **The plain statement over the base field with balance in the field for a key without fixed
traces, over the key checks**: `verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base` with
its hypotheses on the key and the profile replaced by
`Profile.keyChecksPinnedNoFixed .binary k false true`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_checked {P : Profile}
    {k : Key} (hchk : P.keyChecksPinnedNoFixed .binary k false true = true) :
    ∃ sys, k.toPinnedSystem = some sys ∧
    (let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksPinnedNoFixed_spec hchk
  obtain ⟨-, hfri, hadm, hpin, hmain, -, hpl⟩ := pinnedSysOk_spec hsys
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
  exact ⟨sys, hks, verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base hw hck hks hnf hma
    hbl hqn hqpow hcpow hadm hpin hmain (hpl rfl) default⟩

end Cryptix.CertiFRI.P3.KeyChecked
