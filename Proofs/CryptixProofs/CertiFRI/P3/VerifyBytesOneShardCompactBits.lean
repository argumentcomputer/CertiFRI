import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.KeyChecksOneShard
import CryptixProofs.CertiFRI.P3.KeyChecksImported
import CryptixProofs.CertiFRI.P3.KeyChecksCompactSingle
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesImportedFieldBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractBaseTight
import CryptixProofs.CertiFRI.P3.VerifyCompactBytesBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesWeak
import CryptixProofs.CertiFRI.P3.CompactWeak

/-!
# 124-bit soundness and 124.1-bit knowledge corollaries for one-shard and compact verifiers

Composes the production `_tight` soundness and knowledge theorems of the one-shard byte-level
verifier (`verifyBytes`, `verifyBytesWeak`), the compact one-shard batch verifier
(`verifyCompactBytes`), and the compact single-proof verifier (`verifyCompactSingleBytes`,
`verifyCompactSingleBytesWeak`) with `TightBound.tightBound_bits_124` (124 bits for soundness) and
`TightBound.tightBoundE_bits_124_1` (124.1 bits for one-shard knowledge), plus `cBound_bits_123_7`
for the `QueryBound`-only checked theorems.

Because every theorem in these families enforces `P.bounds.shards = 1`, no extra shard-count
hypothesis is needed: `2 * NT + N ≤ 2 ^ 48` and `SQ ≤ 2 * (2 * NT + N)` are discharged
unconditionally from `wireOk` and `fixedTraceOk` (or `NT = 0` without fixed traces).
-/

namespace Cryptix.CertiFRI.P3.OneShardCompactBits

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  VerifyBytesUnpinnedBase VerifyBytesUnpinnedMultiKeyed VerifyBytesUnpinnedExtract
  VerifyCompactBytes VerifyBytesCompactSingle KeyChecked TranscriptSim TightBound

private theorem oneShard_tight_bits_124_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBound 1 (fixedRootQueries starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_keyWith_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBound_bits_124 1 _ _ _ Q W (by decide) hN hSQ

private theorem oneShard_tight_bits_124_imported {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBound 1 (fixedRootQueries starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBound_bits_124 1 _ _ _ Q W (by decide) hN hSQ

private theorem oneShard_tight_bits_124_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBound 1 0
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      ((Q + ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards + W : ℕ) : ℝ) /
        2 ^ 124 := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (Nat.zero_le _) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds 0 hS
  have h := tightBound_bits_124 1 0 _ _ Q W (by decide) hN hSQ
  simpa only [Nat.zero_add] using h

private theorem oneShard_tightE_bits_124_1_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 (fixedRootQueries starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_keyWith_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBoundE_bits_124_1 1 _ _ _ Q W (by decide) hN hSQ

private theorem oneShard_tightE_bits_124_1_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      ((Q + ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (Nat.zero_le _) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds 0 hS
  have h := tightBoundE_bits_124_1 1 0 _ _ Q W (by decide) hN hSQ
  simpa only [Nat.zero_add] using h

/-! ## One-shard byte-level soundness (124 bits) -/

/-- **124-bit one-shard soundness (binary, imported key, field balance, base-field tables)**
for any `qlog` (`verifyBytesOfWith`). -/
theorem verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_tightWith (qlog := qlog)
      hdec hw hck hks hT hroot hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit one-shard soundness (binary, imported key, shipped)**. -/
theorem verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit one-shard soundness (`compact400KBBalanced`, imported key, shipped)**. -/
theorem verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit one-shard soundness (`ultraCompact400KBZk`, imported key, shipped)**. -/
theorem verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit one-shard soundness (`compact400KBFast`, imported key, shipped)**. -/
theorem verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit weak one-shard soundness (binary, imported key)**. -/
theorem verifyBytesWeak_oneShard_soundness_v6_569_imported_plain_field_base_bits_124 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
  verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124With (qlog := fun _ => 0)
    hdec hw hck hks hT hroot hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀

/-- **124-bit weak one-shard soundness (`compact400KBBalanced`, imported key)**. -/
theorem verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit weak one-shard soundness (`ultraCompact400KBZk`, imported key)**. -/
theorem verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-- **124-bit weak one-shard soundness (`compact400KBFast`, imported key)**. -/
theorem verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_tight
      hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hshards1 Q W)⟩

/-! ## One-shard byte-level knowledge soundness (124.1 bits via `tightBoundE_bits_124_1`) -/

/-- **124.1-bit one-shard knowledge soundness (binary, generated key, field balance, base-field
tables)**. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_tight hw hck hks hT hshards1 hma
      hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **124.1-bit one-shard knowledge soundness (`compact400KBBalanced`, generated key, field
balance, base-field tables)**. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **124.1-bit one-shard knowledge soundness (`ultraCompact400KBZk`, generated key, field
balance, base-field tables)**. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **124.1-bit one-shard knowledge soundness (`compact400KBFast`, generated key, field
balance, base-field tables)**. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_tight hw hck hks hT hshards1 hfri
      hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

/-- **124.1-bit one-shard knowledge soundness (binary, no fixed traces, field balance, base-field
tables)**. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_tight hw hck hks hnf hshards1
      hma hbl hqn hqpow hcpow hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

/-! ## Compact one-shard batch soundness (124 bits) -/

/-- **124-bit soundness of `Profile.verifyCompactBytes` (`compact400KBBalanced`, generated key,
field balance, base-field tables)**. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_keyed hw hks hT hshards1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactBytes` (`ultraCompact400KBZk`, generated key,
field balance, base-field tables)**. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_keyed hw hks hT hshards1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactBytes` (`compact400KBFast`, generated key,
field balance, base-field tables)**. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_tight hw hck hks hT hshards1 hfri
      hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_keyed hw hks hT hshards1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactBytes` (`compact400KBBalanced`, no fixed traces,
field balance, base-field tables)**. -/
theorem verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_bits_124
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hshards1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactBytes` (`ultraCompact400KBZk`, no fixed traces,
field balance, base-field tables)**. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hshards1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactBytes` (`compact400KBFast`, no fixed traces,
field balance, base-field tables)**. -/
theorem verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_bits_124
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf hshards1
      hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hshards1 Q W)⟩

/-! ## Compact single-proof soundness (shipped and weak, 124 bits) -/

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWith` (`compact400KBBalanced`,
imported key, checked, field balance, base-field tables)** for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balanced vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tightWith
      (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBBalanced`,
imported key, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balanced vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWeak` (`compact400KBBalanced`,
imported key, checked)**. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balanced vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124With
    (qlog := fun _ => 0) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWith` (`ultraCompact400KBZk`,
imported key, checked)** for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZk vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tightWith
      (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`ultraCompact400KBZk`,
imported key, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZk vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWeak` (`ultraCompact400KBZk`,
imported key, checked)**. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZk vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124With
    (qlog := fun _ => 0) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWith` (`compact400KBFast`,
imported key, checked)** for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fast vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tightWith
      (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBFast`,
imported key, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fast vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWeak` (`compact400KBFast`,
imported key, checked)**. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fast vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :=
  verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124With
    (qlog := fun _ => 0) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBBalanced`, no fixed
traces, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨sys', hks', hw, -, -, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, hcongr, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight hdec hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨sys, hks, hcongr, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`ultraCompact400KBZk`, no fixed
traces, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨sys', hks', hw, -, -, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, hcongr, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight hdec hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨sys, hks, hcongr, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBFast`, no fixed
traces, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨sys', hks', hw, -, -, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, hcongr, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight hdec hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨sys, hks, hcongr, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWith` (`compact400KBBalancedLb5`,
imported key, checked)** for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_tightWith
      (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBBalancedLb5`,
imported key, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWeak` (`compact400KBBalancedLb5`,
imported key, checked)**. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1BalancedLb5_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :=
  verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_bits_124With
    (qlog := fun _ => 0) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWith` (`ultraCompact400KBZkLb5`,
imported key, checked)** for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_tightWith
      (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`ultraCompact400KBZkLb5`,
imported key, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWeak` (`ultraCompact400KBZkLb5`,
imported key, checked)**. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1UltraZkLb5_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :=
  verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_bits_124With
    (qlog := fun _ => 0) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWith` (`compact400KBFastLb5`,
imported key, checked)** for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_bits_124With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_tightWith
      (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_imported hw hks hT hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBFastLb5`,
imported key, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytesWeak` (`compact400KBFastLb5`,
imported key, checked)**. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1FastLb5_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :=
  verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_bits_124With
    (qlog := fun _ => 0) hchk

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBBalancedLb5`, no fixed
traces, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balancedLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨sys', hks', hw, -, -, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, hcongr, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_tight hdec hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨sys, hks, hcongr, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`ultraCompact400KBZkLb5`, no fixed
traces, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZkLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨sys', hks', hw, -, -, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, hcongr, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_tight hdec hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨sys, hks, hcongr, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hs1 Q W)⟩

/-- **124-bit soundness of `Profile.verifyCompactSingleBytes` (`compact400KBFastLb5`, no fixed
traces, checked)**. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_bits_124
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fastLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨sys', hks', hw, -, -, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, hcongr, verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_tight hdec hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨sys, hks, hcongr, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (oneShard_tight_bits_124_noFixed hw hks hs1 Q W)⟩

/-! ## Earlier `cBound` security levels (123.7 bits for one-shard `QueryBound`-only theorems) -/

/-- **123.7-bit one-shard soundness (`QueryBound Q` alone, all presets, imported key, checked)**
for any `qlog`. -/
theorem verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7With
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (123.7 : ℝ)) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_imported_plain_field_base_checkedWith (qlog := qlog) hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q hadv output =>
    prob_le_of_min_le ((hb A adv Q hadv output).trans (le_of_eq (cBound_eq _ _ _ _ _).symm))
      (cBound_bits_123_7 P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q
        (by positivity) le_rfl (by omega)
        (two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16
          (numQueries_lt_of_toSystem hw hks))
        (unpinnedSQ_le_two_mul sys P.bounds _ hS16))⟩

/-- **123.7-bit one-shard soundness (`QueryBound Q` alone, all presets, imported key, checked,
shipped)**. -/
theorem verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (123.7 : ℝ)) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_soundness_imported_plain_field_base_checked hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q hadv output =>
    prob_le_of_min_le ((hb A adv Q hadv output).trans (le_of_eq (cBound_eq _ _ _ _ _).symm))
      (cBound_bits_123_7 P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q
        (by positivity) le_rfl (by omega)
        (two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16
          (numQueries_lt_of_toSystem hw hks))
        (unpinnedSQ_le_two_mul sys P.bounds _ hS16))⟩

/-- **123.7-bit weak one-shard soundness (`QueryBound Q` alone, all presets, imported key,
checked)**. -/
theorem verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (123.7 : ℝ)) :=
  verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7With
    (qlog := fun _ => 0) hchk

/-- **123.7-bit one-shard knowledge soundness (`QueryBound Q` alone, all presets, generated key,
checked)**. -/
theorem verifyBytes_oneShard_knowledge_keyed_plain_field_checked_cBound_bits_123_7
    {P : Profile} {pre : Preset} {k₀ : Key} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShard pre k₀ T false true = true) :
    ∃ sys, (keyWith k₀ default).toSystem = some sys ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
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
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (123.7 : ℝ)) := by
  obtain ⟨sys', hks', hw, -, hT, hsys⟩ := keyChecksOneShard_spec hchk
  obtain ⟨-, hs1, -, -, -, -⟩ := oneShardSysOk_spec hsys
  obtain ⟨sys, hks, verifyM, hv, hb⟩ :=
    verifyBytes_oneShard_knowledge_keyed_plain_field_checked hchk
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  refine ⟨sys, hks, verifyM, hv, fun A adv Q hadv output =>
    prob_le_of_min_le ((hb A adv Q hadv output).trans (le_of_eq ?_))
      (cBound_bits_123_7 (ε := (3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) P.bounds.shards
        (fixedRootQueries starkModel sys T)
        (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q
        (by positivity) (by norm_num) (by omega)
        (two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16
          (numQueries_lt_of_keyWith_toSystem hw hks))
        (unpinnedSQ_le_two_mul sys P.bounds _ hS16))⟩
  have h257 : (2 : ℝ) ^ 257 = (2 : ℝ) ^ 256 * 2 := pow_succ 2 256
  unfold cBoundE hybridLossCost
  rw [h257]
  generalize (2 : ℝ) ^ 256 = d256
  generalize (2 : ℝ) ^ 128 = d128
  generalize (2 : ℝ) ^ 150 = d150
  ring

end Cryptix.CertiFRI.P3.OneShardCompactBits
