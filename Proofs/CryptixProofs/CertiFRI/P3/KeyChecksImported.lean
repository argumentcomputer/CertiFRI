import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedImportedField
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedImportedField
import CryptixProofs.CertiFRI.P3.UnpinnedMultiLb5

/-!
# The imported-key theorems with balance in the field, over the key checkers

The soundness theorems for key bytes produced elsewhere with balance in the field
(`P3/VerifyBytesPinnedImportedField.lean`, `P3/VerifyBytesUnpinnedImportedField.lean`), restated
with a single hypothesis on the key bytes, the fixed traces and the profile: the imported-key
checker of their family returning `true` with `balance = false` and `plain = true`
(`Cryptix/CertiFRI/P3/KeyChecks.lean`), which decodes the key and recomputes its root from the fixed
traces. One theorem covers the presets at which the statement is proved:

| Theorem | Checker | Presets |
|---|---|---|
| `verifyBytesPinned_soundness_imported_plain_field_base_checked` | `keyChecksPinnedImported pre vkBytes T false true` | binary, balanced, ultraZk |
| `verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked` | `keyChecksPinnedImported .binary vkBytes T false true` | binary |
| `verifyBytes_oneShard_soundness_imported_plain_field_base_checked` | `keyChecksOneShardImported pre vkBytes T false true` | all four |
-/

namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned ByteLinkSoundness Cryptix.CertiFRI.P3.Wire
  GoldilocksExt3 ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed TranscriptSim
  TightBound VerifyBytesPinnedImported VerifyBytesUnpinnedBase

/-- **Pinned soundness for imported key bytes with balance in the field, over the key checks.**
If `Profile.keyChecksPinnedImported pre vkBytes T false true` returns `true`, the bytes decode to a
key `k` with pinned system `sys`, and the statement of
`verifyBytesPinned_soundness_v6_569_imported_plain_field_base` (at `pre = .binary`) or
`verifyBytesPinned_soundness_ep1{Balanced,UltraZk}_imported_plain_field_base` holds of them. -/
theorem verifyBytesPinned_soundness_imported_plain_field_base_checked {P : Profile}
    {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true) :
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
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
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
  obtain ⟨hpre, hfri, hadm, hpin, hmain, -, hpl⟩ := pinnedSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨k, sys, hdec, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytesPinned_soundness_v6_569_imported_plain_field_base hdec hw hck hks hT hroot
      hma hbl hqn hqpow hcpow hadm hpin hmain hplainC default
  | balanced =>
    exact verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base hdec hw hck hks hT
      hroot (Preset.friOk_balanced hfri) hadm hpin hmain hplainC default
  | ultraZk =>
    exact verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base hdec hw hck hks hT
      hroot (Preset.friOk_ultraZk hfri) hadm hpin hmain hplainC default
  | fast | balancedLb5 | ultraZkLb5 | fastLb5 => exact absurd hpre (by decide)

/-- `verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toPinnedSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOfWith qlog G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOfWith qlog G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨-, hfri, hadm, hpin, hmain, -, hpl⟩ := pinnedSysOk_spec hsys
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
  exact ⟨k, sys, hdec, hks, (verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tightWith (qlog := qlog))
    hdec hw hck hks hT hroot hma hbl hqn hqpow hcpow hadm hpin hmain (hpl rfl) default⟩

/-- **The tight form of `verifyBytesPinned_soundness_imported_plain_field_base_checked` at the
binary preset**: `verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight` over
`Profile.keyChecksPinnedImported .binary vkBytes T false true`. -/
theorem verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T false true = true) :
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) := by
  simp only [Profile.verifyBytesPinnedOf_eq_with, fixedCheckOf_eq_with]
  exact verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith (qlog := Stark.quotientLog)
    (hchk := hchk) ..

/-- `verifyBytes_oneShard_soundness_imported_plain_field_base_checked`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytes_oneShard_soundness_imported_plain_field_base_checkedWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOfWith (qlog := qlog) G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨k, sys, hdec, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact (verifyBytes_oneShard_soundness_v6_569_imported_plain_field_baseWith (qlog := qlog)) hdec hw hck hks hT hroot
      hs1 hma hbl hqn hqpow hcpow hadm hnum hplainC default
  | balanced =>
    exact (verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_baseWith (qlog := qlog)) hdec hw hck hks hT
      hroot hs1 (Preset.friOk_balanced hfri) hadm hnum hplainC default
  | ultraZk =>
    exact (verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_baseWith (qlog := qlog)) hdec hw hck hks hT
      hroot hs1 (Preset.friOk_ultraZk hfri) hadm hnum hplainC default
  | fast =>
    exact (verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_baseWith (qlog := qlog)) hdec hw hck hks hT
      hroot hs1 (Preset.friOk_fast hfri) hadm hnum hplainC default
  | balancedLb5 =>
    exact (verifyBytes_oneShard_soundness_lb5_imported_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.balancedLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_balancedLb5 hfri)
      hadm hnum hplainC default
  | ultraZkLb5 =>
    exact (verifyBytes_oneShard_soundness_lb5_imported_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.ultraZkLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_ultraZkLb5 hfri)
      hadm hnum hplainC default
  | fastLb5 =>
    exact (verifyBytes_oneShard_soundness_lb5_imported_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.fastLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_fastLb5 hfri)
      hadm hnum hplainC default

/-- **One-shard soundness for imported key bytes with balance in the field, over the key
checks.** If `Profile.keyChecksOneShardImported pre vkBytes T false true` returns `true`, the bytes
decode to a key `k` with system `sys` without pinning, and the statement of
`verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base` (at `pre = .binary`) or
`verifyBytes_oneShard_soundness_ep1{Balanced,UltraZk,Fast}_imported_plain_field_base` holds of
them. -/
theorem verifyBytes_oneShard_soundness_imported_plain_field_base_checked {P : Profile}
    {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyBytesOf_eq_with, fixedBatchCheckOf_eq_with]
  exact verifyBytes_oneShard_soundness_imported_plain_field_base_checkedWith (qlog := Stark.quotientLog) (hchk := hchk)

end Cryptix.CertiFRI.P3.KeyChecked
