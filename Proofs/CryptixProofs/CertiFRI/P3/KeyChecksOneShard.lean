import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyedField
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast
import CryptixProofs.CertiFRI.P3.UnpinnedMultiLb5
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlain

/-!
# The one-shard byte-level theorems over the key checkers

Each theorem here is a theorem about `Profile.verifyBytes` for batches of one shard, proved at the
four presets with the same statement (the agreement parameter of the extractors being
`Preset.theta`), restated once for every preset `pre` with a single hypothesis on the key, its
fixed traces and the profile, the checker of its family returning `true`
(`Cryptix/CertiFRI/P3/KeyChecks.lean`), besides the query bound of the adversary:

| Theorem | Checker | Conclusion |
|---|---|---|
| `verifyBytes_oneShard_soundness_keyed_checked` | `keyChecksOneShard pre k₀ T true false` | `OneShardStatementHolds` |
| `verifyBytes_oneShard_soundness_keyed_plain_field_checked` | `keyChecksOneShard pre k₀ T false true` | `OneShardStatementHoldsFieldPlain` |
| `verifyBytes_oneShard_knowledge_keyed_plain_field_checked` | `keyChecksOneShard pre k₀ T false true` | `ExtractedFieldPlainValidBytesU` |
| `verifyBytes_oneShard_soundness_noFixed_plain_field_checked` | `keyChecksOneShardNoFixed pre k true` | `OneShardStatementHoldsFieldPlain` at `emptyTrace sys` |
| `verifyBytes_oneShard_knowledge_noFixed_plain_field_checked` | `keyChecksOneShardNoFixed pre k true` | `ExtractedFieldPlainValidBytesK` at `emptyTrace sys` |
-/

namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed VerifyBytesUnpinnedNoFixed
  VerifyBytesUnpinnedExtract
open Polynomial

/-- **Soundness of the verifier for one shard and a key generated from fixed traces, over the key
checks.** If `Profile.keyChecksOneShard pre k₀ T true false` returns `true`, the template `k₀`
describes a system `sys` without pinning and the statement of
`verifyBytes_oneShard_soundness_v6_569_keyed` (at `pre = .binary`) or
`verifyBytes_oneShard_soundness_ep1{Balanced,UltraZk,Fast}_keyed` holds of it. -/
theorem verifyBytes_oneShard_soundness_keyed_checked {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedTrace Goldilocks} (hchk : P.keyChecksOneShard pre k₀ T true false = true) :
    ∃ sys, (keyWith k₀ default).toSystem = some sys ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksOneShard_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, hbal, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨hkey, hstmt⟩ := hbal rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytes_oneShard_soundness_v6_569_keyed hw hck hks hT hs1 hma hbl hqn hqpow hcpow
      hadm hnum hkey hstmt default
  | balanced =>
    exact verifyBytes_oneShard_soundness_ep1Balanced_keyed hw hck hks hT hs1
      (Preset.friOk_balanced hfri) hadm hnum hkey hstmt default
  | ultraZk =>
    exact verifyBytes_oneShard_soundness_ep1UltraZk_keyed hw hck hks hT hs1
      (Preset.friOk_ultraZk hfri) hadm hnum hkey hstmt default
  | fast =>
    exact verifyBytes_oneShard_soundness_ep1Fast_keyed hw hck hks hT hs1
      (Preset.friOk_fast hfri) hadm hnum hkey hstmt default
  | balancedLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_keyed Lb5OneShardPreset.balancedLb5 hw hck hks hT hs1
      (Preset.friOk_balancedLb5 hfri) hadm hnum hkey hstmt default
  | ultraZkLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_keyed Lb5OneShardPreset.ultraZkLb5 hw hck hks hT hs1
      (Preset.friOk_ultraZkLb5 hfri) hadm hnum hkey hstmt default
  | fastLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_keyed Lb5OneShardPreset.fastLb5 hw hck hks hT hs1
      (Preset.friOk_fastLb5 hfri) hadm hnum hkey hstmt default

/-- **The plain statement with balance in the field for one shard and a key generated from fixed
traces, over the key checks.** The statement of
`verifyBytes_oneShard_soundness_v6_569_keyed_plain_field` and
`verifyBytes_oneShard_soundness_ep1{Balanced,UltraZk,Fast}_keyed_plain_field`. -/
theorem verifyBytes_oneShard_soundness_keyed_plain_field_checked {P : Profile} {pre : Preset}
    {k₀ : Key} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShard pre k₀ T false true = true) :
    ∃ sys, (keyWith k₀ default).toSystem = some sys ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksOneShard_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytes_oneShard_soundness_v6_569_keyed_plain_field hw hck hks hT hs1 hma hbl hqn
      hqpow hcpow hadm hnum hplainC default
  | balanced =>
    exact verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field hw hck hks hT hs1
      (Preset.friOk_balanced hfri) hadm hnum hplainC default
  | ultraZk =>
    exact verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field hw hck hks hT hs1
      (Preset.friOk_ultraZk hfri) hadm hnum hplainC default
  | fast =>
    exact verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field hw hck hks hT hs1
      (Preset.friOk_fast hfri) hadm hnum hplainC default
  | balancedLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_keyed_plain_field Lb5OneShardPreset.balancedLb5 hw hck
      hks hT hs1 (Preset.friOk_balancedLb5 hfri) hadm hnum hplainC default
  | ultraZkLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_keyed_plain_field Lb5OneShardPreset.ultraZkLb5 hw hck
      hks hT hs1 (Preset.friOk_ultraZkLb5 hfri) hadm hnum hplainC default
  | fastLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_keyed_plain_field Lb5OneShardPreset.fastLb5 hw hck
      hks hT hs1 (Preset.friOk_fastLb5 hfri) hadm hnum hplainC default

/-- **Straight-line extraction of plain witnesses for one shard and a key generated from fixed
traces, over the key checks.** The statement of
`verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field` and
`verifyBytes_oneShard_knowledge_ep1{Balanced,UltraZk,Fast}_keyed_plain_field`, at the agreement
`pre.theta`. -/
theorem verifyBytes_oneShard_knowledge_keyed_plain_field_checked {P : Profile} {pre : Preset}
    {k₀ : Key} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShard pre k₀ T false true = true) :
    ∃ sys, (keyWith k₀ default).toSystem = some sys ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesU k₀ sys T P.bounds pre.theta l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hT, hsys⟩ := keyChecksOneShard_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field hw hck hks hT hs1 hma hbl hqn
      hqpow hcpow hadm hnum hplainC default
  | balanced =>
    exact verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field hw hck hks hT hs1
      (Preset.friOk_balanced hfri) hadm hnum hplainC default
  | ultraZk =>
    exact verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field hw hck hks hT hs1
      (Preset.friOk_ultraZk hfri) hadm hnum hplainC default
  | fast =>
    exact verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field hw hck hks hT hs1
      (Preset.friOk_fast hfri) hadm hnum hplainC default
  | balancedLb5 =>
    exact verifyBytes_oneShard_knowledge_lb5_keyed_plain_field Lb5OneShardPreset.balancedLb5 hw hck
      hks hT hs1 (Preset.friOk_balancedLb5 hfri) hadm hnum hplainC default
  | ultraZkLb5 =>
    exact verifyBytes_oneShard_knowledge_lb5_keyed_plain_field Lb5OneShardPreset.ultraZkLb5 hw hck
      hks hT hs1 (Preset.friOk_ultraZkLb5 hfri) hadm hnum hplainC default
  | fastLb5 =>
    exact verifyBytes_oneShard_knowledge_lb5_keyed_plain_field Lb5OneShardPreset.fastLb5 hw hck
      hks hT hs1 (Preset.friOk_fastLb5 hfri) hadm hnum hplainC default

/-- **The plain statement with balance in the field for one shard and a key without fixed traces,
over the key checks.** The statement of `verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field`
and `verifyBytes_oneShard_soundness_ep1{Balanced,UltraZk,Fast}_noFixed_plain_field`. -/
theorem verifyBytes_oneShard_soundness_noFixed_plain_field_checked {P : Profile} {pre : Preset}
    {k : Key} (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field hw hck hks hnf hs1 hma hbl
      hqn hqpow hcpow hadm hnum hplainC default
  | balanced =>
    exact verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field hw hck hks hnf hs1
      (Preset.friOk_balanced hfri) hadm hnum hplainC default
  | ultraZk =>
    exact verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field hw hck hks hnf hs1
      (Preset.friOk_ultraZk hfri) hadm hnum hplainC default
  | fast =>
    exact verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field hw hck hks hnf hs1
      (Preset.friOk_fast hfri) hadm hnum hplainC default
  | balancedLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_noFixed_plain_field Lb5OneShardPreset.balancedLb5 hw
      hck hks hnf hs1 (Preset.friOk_balancedLb5 hfri) hadm hnum hplainC default
  | ultraZkLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_noFixed_plain_field Lb5OneShardPreset.ultraZkLb5 hw
      hck hks hnf hs1 (Preset.friOk_ultraZkLb5 hfri) hadm hnum hplainC default
  | fastLb5 =>
    exact verifyBytes_oneShard_soundness_lb5_noFixed_plain_field Lb5OneShardPreset.fastLb5 hw
      hck hks hnf hs1 (Preset.friOk_fastLb5 hfri) hadm hnum hplainC default

/-- **Straight-line extraction of plain witnesses for one shard and a key without fixed traces,
over the key checks.** The statement of
`verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field` and
`verifyBytes_oneShard_knowledge_ep1{Balanced,UltraZk,Fast}_noFixed_plain_field`, at the agreement
`pre.theta`. -/
theorem verifyBytes_oneShard_knowledge_noFixed_plain_field_checked {P : Profile} {pre : Preset}
    {k : Key} (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesK k sys (emptyTrace sys) P.bounds pre.theta l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hplainC := hpl rfl
  refine ⟨sys, hks, ?_⟩
  cases pre with
  | binary =>
    obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := Preset.friOk_binary hfri
    exact verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field hw hck hks hnf hs1 hma hbl
      hqn hqpow hcpow hadm hnum hplainC default
  | balanced =>
    exact verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field hw hck hks hnf hs1
      (Preset.friOk_balanced hfri) hadm hnum hplainC default
  | ultraZk =>
    exact verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field hw hck hks hnf hs1
      (Preset.friOk_ultraZk hfri) hadm hnum hplainC default
  | fast =>
    exact verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field hw hck hks hnf hs1
      (Preset.friOk_fast hfri) hadm hnum hplainC default
  | balancedLb5 =>
    exact verifyBytes_oneShard_knowledge_lb5_noFixed_plain_field Lb5OneShardPreset.balancedLb5 hw
      hck hks hnf hs1 (Preset.friOk_balancedLb5 hfri) hadm hnum hplainC default
  | ultraZkLb5 =>
    exact verifyBytes_oneShard_knowledge_lb5_noFixed_plain_field Lb5OneShardPreset.ultraZkLb5 hw
      hck hks hnf hs1 (Preset.friOk_ultraZkLb5 hfri) hadm hnum hplainC default
  | fastLb5 =>
    exact verifyBytes_oneShard_knowledge_lb5_noFixed_plain_field Lb5OneShardPreset.fastLb5 hw
      hck hks hnf hs1 (Preset.friOk_fastLb5 hfri) hadm hnum hplainC default

end Cryptix.CertiFRI.P3.KeyChecked
